(* The semantics of external calls as ITree events.
   The semantics for the source language ([uprog]) is defined directly.
   The semantics for [sprog] is defined like [Copn] or [Ccall]: evaluate and
   truncate arguments, pure computation, writeback. *)
From mathcomp Require Import ssreflect ssrfun ssrbool seq ssralg eqtype.
From mathcomp Require Import word_ssrZ.
From Coq Require Import ZArith.

From ITree Require Import Basics ITree ITreeFacts Exception.
Import Basics.Monads.

Require Export utils syscall wsize word type low_memory sem_type values.
Require Import it_sems_core_defs core_logics.
Require Import xrutt xrutt_facts rutt_extras.
Require Import arr_normalize.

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

(* Truncado canonico de argumentos de syscalls externas.
   Para arreglos, exigimos que todos los bytes en rango esten inicializados y
   devolvemos la version normalizada (misma representacion FMapAVL para los
   mismos bytes).  Asi, dos argumentos [uincl] dan el MISMO valor, y el evento
   [Ext] es literalmente igual en los dos lados. *)
Definition truncate_val_norm (ty : ctype) (v : value) : exec value :=
  Let v' := truncate_val ty v in
    if v' is Varr n a then
      if all (WArray.is_init a) (ziota 0 n)
      then ok (Varr (normalize a))
      else Error ErrType
    else ok v'.

Definition truncate_vals_norm (tys : seq ctype) (vs : values) : exec values :=
  mapM2 ErrType truncate_val_norm tys vs.

Lemma get8_is_init len (a : WArray.array len) i w :
  WArray.get8 a i = ok w -> WArray.is_init a i.
Proof.
  rewrite /WArray.get8 /assert.
  case: (WArray.in_bound a i) => //=.
  by case: (WArray.is_init a i).
Qed.

Lemma uincl_is_init len (a1 a2 : WArray.array len) i :
  WArray.uincl a1 a2 ->
  WArray.is_init a1 i ->
  WArray.in_bound a1 i ->
  WArray.is_init a2 i.
Proof.
  move=> hu hi hb.
  move: hi; rewrite /WArray.is_init.
  case hg : (Mz.get a1.(WArray.arr_data) i) => [w|] //.
  move=> _.
  have hg1 : WArray.get8 a1 i = ok w
    by rewrite /WArray.get8 /assert hb /WArray.is_init hg /=.
  have hg2 : WArray.get8 a2 i = ok w by apply: uincl_get8 hu hg1.
  by apply: get8_is_init hg2.
Qed.

Lemma all_is_init_uincl len (a1 a2 : WArray.array len) :
  all (WArray.is_init a1) (ziota 0 len) ->
  WArray.uincl a1 a2 ->
  all (WArray.is_init a2) (ziota 0 len).
Proof.
  move=> h1 hu; apply/allP => i hi.
  have hb : WArray.in_bound a1 i
    by apply/WArray.in_boundP; apply: in_ziota_bounds hi.
  apply: uincl_is_init hu _ hb.
  by move/allP: h1 => h1; apply: h1.
Qed.

(* Igualdad del truncado canonico para dos valores [uincl]. *)
Lemma truncate_val_norm_eq ty v1 v2 v1' :
  value_uincl v1 v2 ->
  truncate_val_norm ty v1 = ok v1' ->
  truncate_val_norm ty v2 = ok v1'.
Proof.
  move=> hu htr.
  move: htr; case: ty => [| | n | ws] => htr.
  - rewrite /truncate_val_norm in htr.
    case htr0 : (truncate_val cbool v1) => [v0|err].
    + rewrite htr0 in htr.
      move: htr0 => /truncate_val_typeE [b hb hv].
      rewrite hb in hu.
      move: hu => /value_uinclE h2.
      rewrite hv in htr.
      move: htr => /= [hv1].
      rewrite h2 -hv1.
      by rewrite /truncate_val_norm /=.
    + by rewrite htr0 in htr.
  - rewrite /truncate_val_norm in htr.
    case htr0 : (truncate_val cint v1) => [v0|err].
    + rewrite htr0 in htr.
      move: htr0 => /truncate_val_typeE [z hz hv].
      rewrite hz in hu.
      move: hu => /value_uinclE h2.
      rewrite hv in htr.
      move: htr => /= [hv1].
      rewrite h2 -hv1.
      by rewrite /truncate_val_norm /=.
    + by rewrite htr0 in htr.
  - rewrite /truncate_val_norm in htr.
    case htr0 : (truncate_val (carr n) v1) => [v0|err].
    + rewrite htr0 in htr.
      move: htr0 => /truncate_val_typeE [a ha hv].
      rewrite ha in hu.
      rewrite hv in htr.
      move: htr; rewrite /=.
      case hdef : (all (WArray.is_init a) (ziota 0 n)) => //.
      move=> [<-].
      move: hu => /value_uinclE [a2 -> hu2].
      rewrite /truncate_val_norm /truncate_val /= WArray.castK /=.
      have hdef2 := all_is_init_uincl hdef hu2.
      by rewrite hdef2 /= (normalize_eq_of_uincl n a a2 hu2 hdef).
    + by rewrite htr0 in htr.
  - rewrite /truncate_val_norm in htr.
    case htr0 : (truncate_val (cword ws) v1) => [v0|err].
    + rewrite htr0 in htr.
      move: htr0 => /truncate_val_typeE [w0 [ws' [w' [hw h1 hv]]]].
      rewrite h1 in hu.
      rewrite hv in htr.
      move: htr; rewrite /= => [<-].
      move: hu => /value_uinclE [ws2 [w2 [-> hu2]]].
      by rewrite /truncate_val_norm /truncate_val /=
                  (word_uincl_truncate hu2 hw) /=.
    + by rewrite htr0 in htr.
Qed.

(* Version a nivel lista: el resultado truncado es el mismo en los dos lados. *)
Lemma mapM2_truncate_val_norm tys vs1' vs1 vs2' :
  truncate_vals_norm tys vs1' = ok vs1 ->
  values_uincl vs1' vs2' ->
  truncate_vals_norm tys vs2' = ok vs1.
Proof.
  rewrite /truncate_vals_norm.
  elim: tys vs1' vs1 vs2' => [ | t tys hrec] [|v1' vs1'] //=.
  + by move=> ? ? [<-] /List_Forall2_inv_l ->; eauto.
  move=> vs1 vs2'; t_xrbindP => v1 htr vs2 htrs <- /List_Forall2_inv_l [v] [vs] [->] [hv hvs].
  have hv1 : truncate_val_norm t v = ok v1 by apply: truncate_val_norm_eq hv htr.
  rewrite hv1 /=.
  by rewrite (hrec vs1' vs2 vs htrs hvs).
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* SEMANTICA: Definimos la semantica de RandomBytes *)
Definition exec_getrandom_u len vs : itree E values :=
  iassert (if vs is [:: v] then is_ok (to_arr len v) else false) ErrType;;
  bs <- trigger (Rnd len);;
  a <- iresult (WArray.fill len bs);;
  Ret [:: Varr a].

(* SEMANTICA: Definimos la semantica de ExternFun *)
Definition exec_externfun_u
  name (args : seq atype) (rets : seq atype) (vargs : values)
  : itree E values :=
  vargs' <- iresult (truncate_vals_norm [seq eval_atype t | t <- args] vargs);;
  vs <- trigger (Ext name vargs');;
  iresult (truncate_vals [seq eval_atype t | t <- rets] vs).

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

(* Definimos los tipos de entrada y salida de las syscalls *)
Definition sc_in_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tin)]. 
  (* map eval_atype (syscall_sig_u o).(scs_tin) *)

Definition sc_out_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tout)].
  (* map eval_atype (syscall_sig_u o).(scs_tout) *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* PROP Compara resultados de syscalls *)
(* La idea es que dos resultados son equivalentes si
 * - Tienen la misma memoria 
 * - Sus valores de salida son similares (TODO: entender bien values_uincl)*)
Definition sc_res_uincl (r1 r2 : mem * values) : Prop :=
  let '(m1, vres1) := r1 in
  let '(m2, vres2) := r2 in
  m1 = m2 /\ values_uincl vres1 vres2.

(* LEMA ( importante ): Igual a `exec_syscallPu_eutt` pero con lxeutt *)
Lemma exec_syscallPu m o vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m o vargs)
    (exec_syscall_u m o vargs').
Proof.
rewrite /exec_syscall_u; case: o => [ws p | name args rets].
- rewrite /exec_getrandom_u => +.
  case: vargs vargs' => [|va [|? vargs]] [|va' [|? vargs']] /List_Forall2_inv //=.
  - by move=> _; rewrite !bind_throw; apply: lxrutt_throw_l.
  - move=> [+ _].
    case ha: (to_arr _ va) => [a|e]; last first.
    + move=> /value_uincl_to_arr_err /(_ ha) ->.
      by rewrite !bind_throw; apply: lxrutt_throw_l.
    move=> /val_uincl_of_val /(_ ha) [/= a' -> {}ha].
    rewrite !bind_ret_l !bind_bind.
    apply: (xrutt_bind (RR := eq)).
    + apply: xrutt_trigger; first exact: RPre_eq_refl.
      by move=> t1 t2 h; apply: RPost_eqI h.
    move=> bs bs' ->.
    apply: xrutt_weaken_v3; last first.
    + apply: xrutt_refl; first by move=> ?? _ _; apply: RPre_eq_refl.
      by move=> ???? _ _; apply: RPost_eqI.
    by move=> [??] _ <-.
  - by move=> [_ /List_Forall2_inv].
  - by move=> [_ /List_Forall2_inv].
  by move=> _; rewrite !bind_throw; apply: lxrutt_throw_l.
- rewrite /exec_externfun_u => huincl.
  case htr: (truncate_vals_norm _ vargs) => [a|e]; last first.
  + by rewrite /iresult /= !bind_throw; apply: lxrutt_throw_l.
  have htr' : truncate_vals_norm [seq eval_atype t | t <- args] vargs' = ok a
    by apply: mapM2_truncate_val_norm htr huincl.
  rewrite htr' /iresult /= !bind_ret_l !bind_bind.
  apply: (xrutt_bind (RR := values_uincl)).
  + apply: xrutt_trigger.
    * exact: RPre_eq_refl.
    * by move=> t1 t2 h; rewrite (RPost_eqI h); apply: values_uincl_refl.
  move=> vs vs' hvs.
  case htr2: (truncate_vals _ vs) => [r|e]; last first.
  + by rewrite /iresult /= !bind_throw; apply: lxrutt_throw_l.
  have [r' htr2' hr] := mapM2_truncate_val htr2 hvs.
  rewrite /truncate_vals htr2' /iresult /= !bind_ret_l.
  apply: xrutt_Ret.
  by split.
Qed.

(*     
            
    := mapM2_truncate_val htr huincl.
  rewrite htr' /iresult /= !bind_ret_l !bind_bind.
  apply: (xrutt_bind (RR := values_uincl)).
  + apply: xrutt_trigger.
    * (* RPre (Ext name a) (Ext name a') *)
      admit.
    * (* RPost ... -> values_uincl t1 t2 *)
      admit.
  move=> vs vs' hvs.
  case htr2: (truncate_vals _ vs) => [r|e]; last first.
  + by rewrite /iresult /= !bind_throw; apply: lxrutt_throw_l.
  have [r' htr2' hr] :
    exists2 r', truncate_vals [seq eval_atype t | t <- rets] vs' = ok r'
              & values_uincl r r'
    := mapM2_truncate_val htr2 hvs.
  rewrite htr2' /iresult /= !bind_ret_l.
  apply: xrutt_Ret.
  by split.
Admitted.
Qed. *)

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
  lutt_eT (* PROPIEDAD SOBRE 1 SOLO ARBOL, EN TODAS LAS HOJAS PASA (l:153)*)
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_u m o vargs).
Proof.
case: o => [ws p | name args rets].
- apply: lutt_bind; first exact: lutt_true.
  by move=> ? _; apply/lutt_Ret'.
- apply: lutt_bind; first exact: lutt_true.
  by move=> ? _; apply/lutt_Ret'.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA ( importante ): La ejecución de la syscall devuelve un resultado que 
                        tiene el tipo correcto según la firma de salida. *)
Lemma exec_syscall_u_typed_res m o vs :
  lutt_eT
    (fun '(_, vs') => truncate_vals (sc_out_u o) vs' = ok vs')
    (exec_syscall_u m o vs).
Proof.
move: o => [ws len | name args rets] /=.
- case: vs => [|v vs].
  - by rewrite /exec_getrandom_u /= !bind_bind bind_throw; apply: lutt_throw.
  rewrite /exec_getrandom_u /=.
  case: vs => [|v2 vs]; last first.
  - by rewrite !bind_bind bind_throw; apply: lutt_throw.
  case: (to_arr (arr_size ws len) v) => [a|e]; last first.
  - by rewrite !bind_throw; apply: lutt_throw.
  rewrite !bind_bind bind_ret_l !bind_bind.
  apply: (lutt_bind (R := fun _ => True)); first exact: lutt_trigger.
  move=> bs _.
  rewrite !bind_bind.
  case: WArray.fill => [a'|e]; last first.
  - by rewrite !bind_throw; apply: lutt_throw.
  rewrite !bind_ret_l; apply/lutt_Ret'.
  by rewrite /truncate_val /= WArray.castK /=.
- rewrite /exec_syscall_u /exec_externfun_u /=.
  case harg: (truncate_vals_norm [seq eval_atype t | t <- args] vs) => [vs0|e].
  + rewrite /= bind_ret_l !bind_bind.
    apply: (lutt_bind (R := fun _ => True)); first exact: lutt_trigger.
    move=> raw _.
    case hres: (truncate_vals (sc_out_u (ExternFun name args rets)) raw) => [vs'|e'].
    * rewrite /= bind_ret_l; apply/lutt_Ret'.
      by apply: truncate_vals_idem hres.
    * rewrite /= bind_throw. by apply: lutt_throw.
  + rewrite /= !bind_throw. by apply: lutt_throw.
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

Definition sc_in_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tin)].
Definition sc_out_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tout)].

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA: Los argumentos de la syscall no son arreglos. *)
Lemma syscall_sig_s_noarr o : all is_not_carr (sc_in_s o).
Proof.
case: o => [ws n | name args rets] //=.
elim: args => //= t args ih; case: t => //=; exact: ih.
Qed.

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

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* TODO For now, syscalls always return bytes. We should generalize the
   writeback to return other stuff. *)

(* SEMANTICA: La semántica de RandomBytes *)
Definition exec_getrandom_s_core
  (args : pointer * pointer) : itree E (seq u8) :=
  trigger (Rnd (wunsigned args.2)).

(* SEMANTICA (importante): La semántica de todas las syscalls: RandomBytes, ... 
                           Notar que su tipo de retorno es bytes *)
Definition sem_syscall o :
  sem_tuple (sc_in_s o) ->
  itree E (seq u8) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_core
  | ExternFun _ _ _ => fun _ => iassert false ErrType;; Ret [::]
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

(* Aplica la escritura en memoria para cada syscall. *)
Definition sem_syscall_store o :
  mem ->
  sem_tuple (sc_in_s o) ->
  seq u8 ->
  exec (mem * sem_tuple (sc_out_s o)) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_store
  | ExternFun _ _ _ => fun _ _ _ => Error ErrType
  end.
Arguments sem_syscall_store : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* SEMANTICA (importante): Ejecución completa de una syscall en el nivel Stack:
 * - Convierte argumentos (cast)
 * - Ejecuta la syscall pura
 * - Realiza el writeback a memoria y retorna la nueva memoria junto a los valores *)
Definition exec_syscall_s m o vs : itree E (mem * values) :=
  args <- iresult (sem_syscall_cast o vs);;
  bytes <- sem_syscall o args;;
  '(m', t) <- iresult (sem_syscall_store o m args bytes);;
  Ret (m', list_ltuple t).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* LEMA: Si dos listas de argumentos son similares (values_uincl) y puedo
         convertir la primera a la firma de entrada de la syscall, entonces 
         puedo convertir la segunda a la misma firma de entrada. *)
Lemma sem_syscall_castP o vargs vargs' t :
  values_uincl vargs vargs' ->
  sem_syscall_cast o vargs = ok t ->
  sem_syscall_cast o vargs' = ok t.
Proof. exact: vuincl_sopn (syscall_sig_s_noarr o). Qed.

(* TODO: ESTE LEMA NO SE USA EN NINGUN LADO ??? *)
Lemma sem_syscall_castE ws n vs args :
  sem_syscall_cast (RandomBytes ws n) vs = ok args ->
  exists v1 v2,
    [/\ vs = [:: v1; v2]
      , to_word Uptr v1 = ok args.1
      & to_word Uptr v2 = ok args.2 ].
Proof.
rewrite /sem_syscall_cast /sem_tuple_of_values /=.
case: vs => [|v1 [|v2 [|??]]] /=; t_xrbindP => //.
by move=> w1 hw1 w2 hw2 <-; exists v1, v2.
Qed.

(* LEMA: Si la syscall escribe correctamente en memoria, entonces la memoria 
        resultante sigue siendo equivalente a la memoria original.*)
Lemma sem_syscall_storeS o m args ans r :
  sem_syscall_store o m args ans = ok r ->
  mem_equiv m r.1.
Proof.
case: o args r => ws n args r /=.
rewrite /exec_getrandom_s_store; t_xrbindP => m' hfill <- /=.
split; first exact: fill_mem_stack_stable hfill.
exact: fill_mem_validw_eq hfill.
all: rewrite /sem_syscall_store /=; case.
all: move=> h; discriminate.
Qed.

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

End StackSyscall.

(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)
(* = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = = =  *)

Arguments sem_syscall {pd} o _.
Arguments sem_syscall_store {pd} o _ _ _.

Section StackSyscallU.

Context
  {pd : PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).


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

End StackSyscallU.
