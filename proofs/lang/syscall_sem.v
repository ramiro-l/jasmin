(* The semantics of external calls as ITree events.
   The semantics for the source language ([uprog]) is defined directly.
   The semantics for [sprog] is defined like [Copn] or [Ccall]: evaluate and
   truncate arguments, pure computation, writeback.

   Las funciones externas ([ExternFun]) se modelan con el evento [Ext]: se
   validan y serializan los argumentos, se dispara el evento y se decodifica la
   respuesta del oraculo a la firma de salida.  Su firma debe ser escalar
   ([extern_scalar]). *)
From mathcomp Require Import ssreflect ssrfun ssrbool seq ssralg eqtype.
From Coq Require Import ZArith.

From ITree Require Import Basics ITree ITreeFacts Exception.
Import Basics.Monads.

Require Export utils syscall wsize word type low_memory sem_type values wseq.
Require Import it_sems_core_defs core_logics.
Require Import xrutt xrutt_facts rutt_extras.

Local Open Scope Z_scope.

Import MonadNotation ITreeNotations.
Local Open Scope monad_scope.

#[global] Instance with_RndEvent_RndExt :
  with_RndEvent (RndEvent +' ExtEvent) :=
  fun T e => inl1 e.

#[global] Instance with_ExtEvent_RndExt :
  with_ExtEvent (RndEvent +' ExtEvent) :=
  fun T e => inr1 e.

#[global] Instance with_RndEventE
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {rE : with_RndEvent E0}
  : with_RndEvent E :=
  fun T e => mfun2 (inr1 (rE T e)).

#[global] Instance with_ExtEventE
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {eE : with_ExtEvent E0}
  : with_ExtEvent E :=
  fun T e => mfun2 (inr1 (eE T e)).

(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)

Section SourceSysCall.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

Context
  {pd: PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).

Implicit Types
  (len : Z)
  (vs : values)
.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Definimos los tipos de entrada y salida de las syscalls *)
Definition sc_in_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tin)]. 
  (* map eval_atype (syscall_sig_u o).(scs_tin) *)

Definition sc_out_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tout)].
  (* map eval_atype (syscall_sig_u o).(scs_tout) *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Cast syscall inputs to signature *)
(* FUN: Convierte los argumentos a los tipos de la firma *)
(* Exactamente sem_tuple_of_values:
 * - Revisa el largo de los argumentos
 * - Revisa que los tipos de los argumentos sean correctos
 * - Ok si todo es correcto, sino error *)
(*  sem_tuple [int, int]  ==>  N x N  *)
(*  sem_tuple_of_values [int, bool] , [1, true]  ==>  (1, true) c (N x B) u err  *)
(*  sem_tuple_of_values [int, int ] , [1, true]  ==>  err  *)
Definition sem_syscall_cast_u o : values -> exec (sem_tuple (sc_in_u o)) :=
  sem_tuple_of_values (sc_in_u o).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* SEMANTICA: Definimos la semantica de RandomBytes *)
Definition exec_getrandom_u len vs : itree E values :=
  iassert (if vs is [:: v] then is_ok (to_arr len v) else false) ErrType;;
  bs <- trigger (Rnd len);;
  a <- iresult (WArray.fill len bs);;
  Ret [:: Varr a].

(* SEMANTICA: Definimos la semantica de las funciones externas *)
Definition exec_externfun_u name args rets vs : itree E values :=
  iassert (extern_scalar args rets) ErrType;;
  a <- iresult (sem_syscall_cast_u (ExternFun name args rets) vs);;
  bss <- iresult (encode_vals (sc_in_u (ExternFun name args rets)) (list_ltuple a));;
  bs  <- trigger (Ext name bss);;
  iresult (vals_of_wseqs (sc_out_u (ExternFun name args rets)) bs).

(* SEMANTICA: Definimos la semantica de todas las syscalls: RandomBytes, ... *)
(*            Notar que su tipo de retorno es memoria y valores *)
Definition exec_syscall_u
  (m : mem) (o : syscall_t) vs : itree E (mem * values) :=
  match o with
  | RandomBytes ws n =>
      let len := arr_size ws n in
      vs' <- exec_getrandom_u len vs;;
      Ret (m, vs')
  | ExternFun name args rets =>
      vs' <- exec_externfun_u name args rets vs;;
      Ret (m, vs')
  end.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* PROP Compara resultados de syscalls *)
(* La idea es que dos resultados son equivalentes si
 * - Tienen la misma memoria 
 * - Sus valores de salida son similares (TODO: entender bien values_uincl)*)
Definition sc_res_uincl (r1 r2 : mem * values) : Prop :=
  let '(m1, vres1) := r1 in
  let '(m2, vres2) := r2 in
  m1 = m2 /\ values_uincl vres1 vres2.

(* El truncado de una lista de argumentos escalares no deja arreglos. *)
Lemma sc_in_u_extern_noarr name args rets :
  all atype_noarr args ->
  all is_not_carr (sc_in_u (ExternFun name args rets)).
Proof.
  move=> h; rewrite /sc_in_u /syscall_sig_u /=.
  elim: args h => [|t ts ih] //=.
  move=> /andP [ht hts].
  have ht' : is_not_carr (eval_atype t) by case: t ht.
  by rewrite ht' ih.
Qed.

(* Si dos listas de argumentos son similares y la primera se convierte a la
   firma de entrada, la segunda se convierte al mismo resultado. *)
Lemma sem_syscall_cast_uP name args rets vargs vargs' t :
  all atype_noarr args ->
  values_uincl vargs vargs' ->
  sem_syscall_cast_u (ExternFun name args rets) vargs = ok t ->
  sem_syscall_cast_u (ExternFun name args rets) vargs' = ok t.
Proof.
  move=> h hu hc.
  rewrite /sem_syscall_cast_u /sem_tuple_of_values in hc *.
  exact: vuincl_sopn (@sc_in_u_extern_noarr name args rets h) hu hc.
Qed.

(* LEMA: Si los argumentos son similares, entonces los resultados tambien *)
(* (con [lxeutt]: si el lado fuente falla, el lado stack no hace falta que
    falle igual, por eso no se puede probar [eutt] en el caso externo) *)
Lemma exec_getrandom_uP m ws p vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m (RandomBytes ws p) vargs)
    (exec_syscall_u m (RandomBytes ws p) vargs').
Proof.
move=> hu.
apply: eutt_lxeutt.
rewrite /exec_syscall_u /exec_getrandom_u.
move: hu.
case: vargs vargs' => [|va [|? vargs]] [|va' [|? vargs']] /List_Forall2_inv //=.
+ by move=> _; rewrite !bind_throw; apply: eqit_throw.
+ move=> [+ _].
  case ha: (to_arr _ va) => [a|e]; last first.
  * move=> /value_uincl_to_arr_err /(_ ha) ->.
    by rewrite !bind_throw; apply: eqit_throw.
  move=> /val_uincl_of_val /(_ ha) [/= a' -> {}ha].
  rewrite !bind_ret_l !bind_bind; apply: eutt_eq_bind => bs.
  rewrite !bind_bind; apply: eutt_eq_bind => b.
  by rewrite !bind_ret_l; apply eutt_Ret.
+ by move=> [_ /List_Forall2_inv].
+ by move=> [_ /List_Forall2_inv].
by move=> _; rewrite !bind_throw; apply: eqit_throw.
Qed.

(* LEMA: Si los argumentos son similares, entonces los resultados tambien *)
(* (para el caso externo; el lado fuente puede fallar antes que el stack) *)
Lemma exec_externfun_uP m name args rets vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m (ExternFun name args rets) vargs)
    (exec_syscall_u m (ExternFun name args rets) vargs').
Proof.
move=> hu.
rewrite /exec_syscall_u /exec_externfun_u /=.
case he: (extern_scalar args rets) => /=; last first.
+ by apply: eutt_lxeutt; rewrite !bind_throw; apply: eqit_throw.
rewrite !bind_ret_l /=.
have hargs : all atype_noarr args.
  by move: he; rewrite /extern_scalar => /andP [].
case h1: (sem_syscall_cast_u (ExternFun name args rets) vargs) => [a1|e1] /=.
+ have h2 : sem_syscall_cast_u (ExternFun name args rets) vargs' = ok a1.
    by apply: sem_syscall_cast_uP hargs hu h1.
  rewrite h2 /= !bind_ret_l /=.
  case henc: (encode_vals (sc_in_u (ExternFun name args rets)) (list_ltuple a1)) => [bss|e] /=.
  * rewrite !bind_ret_l /= !bind_bind.
    apply: (xrutt_bind (RR := eq)).
    -- apply: xrutt_trigger; first exact: RPre_eq_refl.
       by move=> t1 t2 heq; apply: RPost_eqI heq.
    move=> bs r2 heq; subst r2.
    case hd: (vals_of_wseqs (sc_out_u (ExternFun name args rets)) bs) => [vs|e] /=.
    -- rewrite !bind_ret_l.
       apply: xrutt_Ret.
       by split; [reflexivity | exact: values_uincl_refl].
    -- by apply: eutt_lxeutt; rewrite !bind_throw; apply: eqit_throw.
  * by apply: eutt_lxeutt; rewrite /= !bind_throw; apply: eqit_throw.
+ by rewrite /= !bind_bind !bind_throw; apply: lxrutt_throw_l.
Qed.

(* LEMA: Caso general: despacha a [exec_getrandom_uP] y [exec_externfun_uP]. *)
Lemma exec_syscallPu m o vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m o vargs)
    (exec_syscall_u m o vargs').
Proof.
move=> hu; case: o => [ws p | name args rets].
- exact: exec_getrandom_uP hu.
- exact: exec_externfun_uP hu.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* PROP: Equivalencia de memoria *)
(* La idea es que dos estados de memoria son equivalentes si
 * - Tienen la misma estructura de pila
 * - Tienen la misma validación de memoria *)
(*               `validw m1 =3 validw m2`
  “  Para todo acceso (alineación, puntero, tamaño),   ”
  “   validw m1 y validw m2 dan el mismo resultado     ”    *)
Definition mem_equiv m1 m2 := stack_stable m1 m2 /\ validw m1 =3 validw m2.

(* LEMA ( importante ): Si ejecuto esta syscall, la memoria resultante no 
                        rompe la semántica de la memoria *)
Lemma exec_syscallSu m o vargs :
  lutt_eT
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_u m o vargs).
Proof.
case: o => [ws p | name args rets].
- apply: lutt_bind; first exact: lutt_true.
  by move=> ? _; apply/lutt_Ret'.
- rewrite /exec_syscall_u.
  apply: lutt_bind; first exact: lutt_true.
  by move=> ? _; apply/lutt_Ret'.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA: El resultado de [exec_getrandom_u] ya esta truncado a la firma. *)
Lemma exec_getrandom_u_typed_res ws n vs :
  lutt_eT
    (fun vs' => truncate_vals (sc_out_u (RandomBytes ws n)) vs' = ok vs')
    (exec_getrandom_u (arr_size ws n) vs).
Proof.
case: vs => [|v vs].
- by rewrite /exec_getrandom_u /= bind_throw; apply: lutt_throw.
rewrite /exec_getrandom_u /=.
case: vs => [|v2 vs]; last first.
- by rewrite /= bind_throw; apply: lutt_throw.
case: (to_arr (arr_size ws n) v) => [a|e]; last first.
- by rewrite /= !bind_throw; apply: lutt_throw.
rewrite /iassert /= !bind_ret_l /=.
apply: (lutt_bind (R := fun _ => True)); first exact: lutt_trigger.
move=> bs _.
case: WArray.fill => [a'|e]; last first.
- by rewrite /= !bind_throw; apply: lutt_throw.
rewrite /= !bind_ret_l; apply/lutt_Ret'.
by rewrite /truncate_val /= WArray.castK /=.
Qed.

(* LEMA: El resultado de [exec_externfun_u] ya esta truncado a la firma. *)
Lemma exec_externfun_u_typed_res name args rets vs :
  lutt_eT
    (fun vs' => truncate_vals (sc_out_u (ExternFun name args rets)) vs' = ok vs')
    (exec_externfun_u name args rets vs).
Proof.
rewrite /exec_externfun_u.
case: (extern_scalar args rets) => /=; last first.
- by rewrite /iassert /= !bind_throw; apply: lutt_throw.
rewrite /iassert /= !bind_ret_l /=.
apply: lutt_bind; first exact: lutt_true.
move=> a _.
apply: lutt_bind; first exact: lutt_true.
move=> bss _.
apply: (lutt_bind (R := fun _ => True)); first exact: lutt_trigger.
move=> bs _.
apply: lutt_iresult.
- by move=> e h.
- by move=> vs' hvs; exact: vals_of_wseqs_truncate hvs.
Qed.

(* LEMA ( importante ): La ejecución de la syscall devuelve un resultado que 
                        tiene el tipo correcto según la firma de salida. *)
Lemma exec_syscall_u_typed_res m o vs :
  lutt_eT
    (fun '(_, vs') => truncate_vals (sc_out_u o) vs' = ok vs')
    (exec_syscall_u m o vs).
Proof.
case: o => [ws len | name args rets] /=.
- rewrite /exec_syscall_u.
  apply: (lutt_bind (R := fun vs' =>
            truncate_vals (sc_out_u (RandomBytes ws len)) vs' = ok vs')).
  + exact: exec_getrandom_u_typed_res.
  by move=> vs' hvs; apply/lutt_Ret'.
- rewrite /exec_syscall_u.
  apply: (lutt_bind (R := fun vs' =>
            truncate_vals (sc_out_u (ExternFun name args rets)) vs' = ok vs')).
  + exact: exec_externfun_u_typed_res.
  by move=> vs' hvs; apply/lutt_Ret'.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

End SourceSysCall.

(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)

Section StackSyscall.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

Context
  {pd : PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).

Implicit Types
  (o : syscall_t)
  (vs : values)
  (m : mem)
  (p : pointer)
  (len : pointer)
.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Vista stack de la firma (los arrays viajan como punteros). *)
Definition sc_in_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tin)].
Definition sc_out_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tout)].


(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Cast syscall inputs to signature *)
(* FUN: Convierte los argumentos a los tipos de la firma *)
(* Exactamente sem_tuple_of_values:
 * - Revisa el largo de los argumentos
 * - Revisa que los tipos de los argumentos sean correctos
 * - Ok si todo es correcto, sino error *)
(*  sem_tuple [int, int]  ==>  N x N  *)
(*  sem_tuple_of_values [int, bool] , [1, true]  ==>  (1, true) c (N x B) u err  *)
(*  sem_tuple_of_values [int, int ] , [1, true]  ==>  err  *)
Definition sem_syscall_cast o : values -> exec (sem_tuple (sc_in_s o)) :=
  sem_tuple_of_values (sc_in_s o).

(* LEMA: Los argumentos de la syscall no son arreglos. *)
Lemma syscall_sig_s_noarr o : all is_not_carr (sc_in_s o).
Proof.
case: o => [ws n | name args rets] //=.
elim: args => //= t args ih; case: t => //=; exact: ih.
Qed.

(* LEMA: Si dos listas de argumentos son similares (values_uincl) y puedo
         convertir la primera a la firma de entrada de la syscall, entonces 
         puedo convertir la segunda a la misma firma de entrada. *)
Lemma sem_syscall_castP o vargs vargs' t :
  values_uincl vargs vargs' ->
  sem_syscall_cast o vargs = ok t ->
  sem_syscall_cast o vargs' = ok t.
Proof. exact: vuincl_sopn (syscall_sig_s_noarr o). Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Writeback: RandomBytes escribe los bytes en memoria; ExternFun solo valida
   la respuesta del oraculo. *)

(* SEMANTICA: La semántica de RandomBytes *)
Definition exec_getrandom_s_core
  (args : pointer * pointer) : itree E (seq u8) :=
  trigger (Rnd (wunsigned args.2)).

(* SEMANTICA: La semántica de las funciones externas *)
Definition exec_externfun_s_core name args rets
  (a : sem_tuple (sc_in_s (ExternFun name args rets))) :
  itree E (syscall_ans (ExternFun name args rets)) :=
  iassert (extern_scalar args rets) ErrType;;
  bss <- iresult (encode_vals (sc_in_s (ExternFun name args rets)) (list_ltuple a));;
  trigger (Ext name bss).

(* SEMANTICA (importante): La semántica de todas las syscalls: RandomBytes, ... 
                           Notar que su tipo de retorno es bytes o los valores
                           crudos del oraculo en el caso externo. *)
Definition sem_syscall o :
  sem_tuple (sc_in_s o) ->
  itree E (syscall_ans o) :=
  match o as o' return sem_tuple (sc_in_s o') -> itree E (syscall_ans o') with
  | RandomBytes _ _ => exec_getrandom_s_core
  | ExternFun name args rets => @exec_externfun_s_core name args rets
  end.
Arguments sem_syscall : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Writeback *)

(* Escribe los bytes generados dentro de la memoria en la dirección especificada
   para el caso de RandomBytes. *)
Definition exec_getrandom_s_store
  (m : mem)
  (args : pointer * pointer)
  (bytes : seq u8) :
  exec (mem * pointer) :=
  Let m' := fill_mem m args.1 bytes in
  ok (m', args.1).

(* Decodifico y valido la respuesta del oraculo contra la firma de salida.  No
   hay nada que escribir en memoria para el caso externo. *)
Definition exec_externfun_s_store name args rets
  (m : mem)
  (_ : sem_tuple (sc_in_s (ExternFun name args rets)))
  (bs : seq (seq u8)) :
  exec (mem * sem_tuple (sc_out_s (ExternFun name args rets))) :=
  let tout := sc_out_s (ExternFun name args rets) in
  Let vs := vals_of_wseqs tout bs in
  Let t := vals_to_tuple tout vs in
  ok (m, t).

(* Aplica la escritura en memoria para cada syscall. *)
Definition sem_syscall_store o :
  mem ->
  sem_tuple (sc_in_s o) ->
  syscall_ans o ->
  exec (mem * sem_tuple (sc_out_s o)) :=
  match o as o' return
    mem -> sem_tuple (sc_in_s o') -> syscall_ans o' ->
    exec (mem * sem_tuple (sc_out_s o'))
  with
  | RandomBytes _ _ => exec_getrandom_s_store
  | ExternFun name args rets => @exec_externfun_s_store name args rets
  end.
Arguments sem_syscall_store : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* SEMANTICA (importante): Ejecución completa de una syscall en el nivel Stack:
 * - Convierte argumentos (cast)
 * - Ejecuta la syscall pura
 * - Realiza el writeback a memoria y retorna la nueva memoria junto a los valores *)
Definition exec_syscall_s m o vs : itree E (mem * values) :=
  args <- iresult (sem_syscall_cast o vs);;
  ans <- sem_syscall o args;;
  '(m', t) <- iresult (sem_syscall_store o m args ans);;
  Ret (m', list_ltuple t).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA: Si la syscall escribe correctamente en memoria, entonces la memoria 
        resultante sigue siendo equivalente a la memoria original.*)
Lemma sem_syscall_storeS o m args ans r :
  sem_syscall_store o m args ans = ok r ->
  mem_equiv m r.1.
Proof.
case: o args ans r => [ws n args ans r | name tin tout args ans r] /=.
- rewrite /exec_getrandom_s_store; t_xrbindP => m' hfill <- /=.
  split; first exact: fill_mem_stack_stable hfill.
  exact: fill_mem_validw_eq hfill.
by rewrite /exec_externfun_s_store; t_xrbindP=> vs htr t hvt <- /=; split; [apply: mkSS | done].
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA: Si dos listas de argumentos son similares, ejecutar la syscall con
         cualquiera de ellas produce exactamente el mismo resultado.*)
Lemma exec_syscallPs_eq m o vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt eq (exec_syscall_s m o vargs) (exec_syscall_s m o vargs').
Proof.
move=> hu; rewrite /exec_syscall_s.
apply: (xrutt_bind (RR := eq)).
- apply: lxrutt_iresult => args h.
  by exists args => //; exact: sem_syscall_castP hu h.
move=> args _ <-.
apply: xrutt_bind; first by apply: eutt_lxeutt; reflexivity.
move=> ans _ <-.
apply: (xrutt_bind (RR := eq)).
- by apply: lxrutt_iresult => r h; exists r.
by move=> [m1 t] _ <-; apply: xrutt_Ret.
Qed.

(* LEMA (importante): Si dos listas de argumentos son compatibles, ejecutar la 
                      syscall con ellas produce resultados bisimilares.*)
Lemma exec_syscallPs m o vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_s m o vargs)
    (exec_syscall_s m o vargs').
Proof.
move=> u.
apply: xrutt_weaken_v3; last exact: exec_syscallPs_eq u.
by move=> [??] _ <-.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA (importante): Al ejecutar la syscall, la memoria resultante sigue siendo
                      equivalente a la memoria original.*)
Lemma exec_syscallSs m o vargs :
  lutt_eT
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_s m o vargs).
Proof.
rewrite /exec_syscall_s.
apply: lutt_bind; first exact: lutt_true.
move=> args _.
apply: lutt_bind; first exact: lutt_true.
move=> ans _.
apply: (lutt_bind (R := fun r => mem_equiv m r.1)).
- by apply: lutt_iresult => // r /sem_syscall_storeS.
by move=> [m1 t] h; apply/lutt_Ret'/h.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

End StackSyscall.

(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)

Arguments sem_syscall {pd} o _.
Arguments sem_syscall_store {pd} o _ _ _.

Section StackSyscallU.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

Context
  {pd : PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA (super mega importante):
   exec_syscall_u y exec_syscall_s son bisimilares bajo la relación que vincula
   el arreglo producido en el nivel fuente con su representación almacenada en 
   memoria en el nivel stack. *)
Lemma exec_getrandom_u_s m1 m2 ws n v p :
  0 <= arr_size ws n < wbase Uptr ->
  (forall ag bs a,
     to_arr (arr_size ws n) v = ok ag ->
     WArray.fill (arr_size ws n) bs = ok a ->
     exists m2', fill_mem m2 p bs = ok m2') ->
  lxeutt
    (fun (r1 r2 : mem * values) =>
       exists ag bs a,
         [/\ to_arr (arr_size ws n) v = ok ag
           , WArray.fill (arr_size ws n) bs = ok a
           , r1 = (m1, [:: Varr a])
           , fill_mem m2 p bs = ok r2.1
           & r2.2 = [:: Vword p] ])
    (exec_syscall_u m1 (RandomBytes ws n) [:: v])
    (exec_syscall_s m2 (RandomBytes ws n)
       [:: Vword p; Vword (wrepr Uptr (arr_size ws n))]).
Proof.
move=> hlen hfillm.
rewrite /exec_syscall_u /exec_getrandom_u /exec_syscall_s.
rewrite /sem_syscall_cast /sem_tuple_of_values /= !truncate_word_u /=.
rewrite /iassert /=; case hto: (to_arr _ v) => [ag | e];
  last by rewrite !bind_throw; apply: lxrutt_throw_l.
rewrite bind_ret_l bind_ret_l /exec_getrandom_s_core /=.
rewrite wunsigned_repr_small; last exact: hlen.
rewrite !bind_bind.
apply: (xrutt_bind (RR := eq)).
+ apply: xrutt_trigger; first exact: RPre_eq_refl.
  by move=> t1 t2 h; apply: RPost_eqI h.
move=> bs r2 <-; rewrite !bind_bind.
case hfill: (WArray.fill _ _) => [a|e] /=; last first.
+ by rewrite bind_throw; apply: lxrutt_throw_l.
have [m2' hm2'] := hfillm _ _ _ hto hfill.
rewrite bind_ret_l bind_ret_l /exec_getrandom_s_store /= hm2' /= bind_ret_l.
apply: xrutt_Ret.
by exists ag, bs, a.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* El cast de los argumentos solo mira la truncacion canonica. *)
Lemma sem_syscall_cast_truncate o vargs vargs' vs2 a :
  truncate_vals (sc_in_s o) vargs = ok vs2 ->
  truncate_vals (sc_in_s o) vargs' = ok vs2 ->
  sem_syscall_cast o vargs = ok a ->
  sem_syscall_cast o vargs' = ok a.
Proof.
  move=> h1 h2 hcast.
  rewrite /sem_syscall_cast in hcast.
  have [vargs'' [htr happ]] := app_sopn_truncate_val hcast.
  rewrite /truncate_vals in h1.
  rewrite htr in h1.
  have hvs : vs2 = vargs'' by move: h1 => [<-].
  rewrite hvs in h2.
  exact: truncate_val_app_sopn h2 happ.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Si todos los atypes son escalares, la vista stack es la identidad. *)
Lemma map_atype_to_reg_noarr ts :
  all atype_noarr ts -> [seq atype_to_reg t | t <- ts] = ts.
Proof.
elim: ts => [|t ts ih] //=; move=> /andP [ht hts].
by case: t ht => //=; rewrite ih.
Qed.

(* Para una firma escalar, las vistas de fuente y de stack coinciden. *)
Lemma extern_scalar_in name args rets (h : all atype_noarr args) :
  sc_in_u (ExternFun name args rets) = sc_in_s (ExternFun name args rets).
Proof.
rewrite /sc_in_u /sc_in_s /syscall_sig_u /syscall_sig_s /=.
by rewrite map_atype_to_reg_noarr.
Qed.

Lemma extern_scalar_out name args rets (h : all atype_noarr rets) :
  sc_out_u (ExternFun name args rets) = sc_out_s (ExternFun name args rets).
Proof.
rewrite /sc_out_u /sc_out_s /syscall_sig_u /syscall_sig_s /=.
by rewrite map_atype_to_reg_noarr.
Qed.

(* Para una firma externa escalar, las semanticas sin stack y con stack
   coinciden salvo la memoria, que ninguna de las dos toca. *)
Lemma exec_externfun_u_s m1 m2 name args rets vargs vargs' vs2 :
  extern_scalar args rets ->
  truncate_vals (sc_in_s (ExternFun name args rets)) vargs = ok vs2 ->
  truncate_vals (sc_in_s (ExternFun name args rets)) vargs' = ok vs2 ->
  lxeutt
    (fun (r1 r2 : mem * values) =>
       r1.1 = m1 /\ r2.1 = m2 /\ r1.2 = r2.2 /\
       [seq type_of_val v | v <- r1.2] = [seq eval_atype t | t <- rets])
    (exec_syscall_u m1 (ExternFun name args rets) vargs)
    (exec_syscall_s m2 (ExternFun name args rets) vargs').
Proof.
  move=> hsc h1 h2.
  have hscT : extern_scalar args rets = true by exact hsc.
  have [hargs hrets] := andP hscT.
  have hin : sc_in_u (ExternFun name args rets) = sc_in_s (ExternFun name args rets)
    by apply: extern_scalar_in.
  rewrite /exec_syscall_u /exec_syscall_s /exec_externfun_u /iassert hscT /=.
  rewrite !bind_bind !bind_ret_l /=.
  rewrite /sem_syscall_cast_u hin.
  rewrite -/(sem_syscall_cast (ExternFun name args rets)).
  case hcast: (sem_syscall_cast (ExternFun name args rets) vargs) => [a|e].
  + have hcast' : sem_syscall_cast (ExternFun name args rets) vargs' = ok a
      by apply: sem_syscall_cast_truncate h1 h2 hcast.
    rewrite hcast' /=.
    rewrite /sem_syscall /exec_externfun_s_core /iassert hscT /= !bind_ret_l !bind_bind.
    apply: (xrutt_bind (RR := eq)).
    * by apply: eutt_lxeutt; reflexivity.
    move=> bss bss' heq; subst bss'.
    rewrite !bind_bind.
    apply: (xrutt_bind (RR := eq)).
    * apply: xrutt_trigger; first exact: RPre_eq_refl.
      by move=> t1 t2 heq; apply: RPost_eqI heq.
    move=> bs r2 heq; subst r2.
    case hd: (vals_of_wseqs (sc_out_u (ExternFun name args rets)) bs) => [vs|e] /=.
    * have hout : sc_out_u (ExternFun name args rets) =
                 sc_out_s (ExternFun name args rets)
        by apply: extern_scalar_out.
      have hd' : vals_of_wseqs (sc_out_s (ExternFun name args rets)) bs = ok vs
        by rewrite -hout.
      have htr : truncate_vals (sc_out_u (ExternFun name args rets)) vs = ok vs
        by apply: vals_of_wseqs_truncate hd.
      have [t [ht hlt]] := vals_to_tuple_truncate htr.
      rewrite /sem_syscall_store /= /exec_externfun_s_store /=.
      rewrite hd' /= !bind_ret_l.
      rewrite -hout ht /= !bind_ret_l.
      apply: xrutt_Ret.
      split; first reflexivity.
      split; first reflexivity.
      split; first by rewrite hlt.
      have hty := vals_of_wseqs_types hd.
      by rewrite /sc_out_u /= in hty.
    * rewrite !bind_throw.
      apply: lxrutt_throw_l.
  + by rewrite /iresult /= !bind_throw; apply: lxrutt_throw_l.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

End StackSyscallU.
