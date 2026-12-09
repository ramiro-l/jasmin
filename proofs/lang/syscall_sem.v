(* The semantics of external calls as ITree events.
   The semantics for the source language ([uprog]) is defined directly.
   The semantics for [sprog] is defined like [Copn] or [Ccall]: evaluate and
   truncate arguments, pure computation, writeback.

   Las funciones externas ([ExternFun]) se modelan con el evento [Ext]: se
   serializan los argumentos, se dispara el evento y se decodifica la respuesta
   del oraculo a la firma de salida.  Solo se soportan palabras y arreglos
   ([extern_supported_all]).  En stack, los arreglos como argumentos viajan
   como punteros.

   Los resultados arreglo se escriben posicionalmente: el resultado k se
   vuelca en la memoria apuntada por el argumento k (ver [store_extern_rets]).

   Estructura del archivo:
     1. semantica fuente ([uprog]);
     2. vista stack de la firma y cast de entrada;
     3. desreferencia de argumentos para el oraculo;
     4. nucleo stack, writeback y ejecucion completa;
     5. lemas puente fuente/stack. *)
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

(* ========================================================================== *)
(* 1. Source semantics                                                        *)
(* ========================================================================== *)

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

Definition sc_out_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tout)].

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* SEMANTICA: Definimos la semantica de RandomBytes *)
Definition exec_getrandom_u len vs : itree E values :=
  iassert (if vs is [:: v] then is_ok (to_arr len v) else false) ErrType;;
  bs <- trigger (Rnd len);;
  a <- iresult (WArray.fill len bs);;
  Ret [:: Varr a].

(* SEMANTICA: Definimos la semantica de las funciones externas, los arreglos
              no inicializados fallan en encode_vals                          *)
Definition exec_externfun_u name args rets vs : itree E values :=
  iassert (extern_supported_all args rets) ErrType;;
  args_bss <- iresult
    (encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                 (extern_input_values rets vs));;
  rets_bss <- trigger (Ext name args_bss);;
  iresult (vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss).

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

(* Result equivalence for syscalls: same memory and [values_uincl] outputs. *)
Definition sc_res_uincl (r1 r2 : mem * values) : Prop :=
  let '(m1, vres1) := r1 in
  let '(m2, vres2) := r2 in
  m1 = m2 /\ values_uincl vres1 vres2.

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
case he: (extern_supported_all args rets) => /=; last first.
+ by apply: eutt_lxeutt; rewrite !bind_throw; apply: eqit_throw.
rewrite !bind_ret_l /=.
have hu' := extern_input_values_uincl rets hu.
case h1: (encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                     (extern_input_values rets vargs)) => [bss|e] /=.
+ have h2 :
    encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                (extern_input_values rets vargs') = ok bss
    by apply: encode_vals_uincl hu' h1.
  rewrite h2 /= !bind_ret_l /= !bind_bind.
  apply: (xrutt_bind (RR := eq)).
  * apply: xrutt_trigger; first exact: RPre_eq_refl.
    by move=> t1 t2 heq; apply: RPost_eqI heq.
  move=> bs r2 heq; subst r2.
  case hd: (vals_of_wseqs [seq eval_atype t | t <- rets] bs) => [vs|e] /=.
  * rewrite !bind_ret_l.
    apply: xrutt_Ret.
    by split; [reflexivity | exact: values_uincl_refl].
  * by apply: eutt_lxeutt; rewrite !bind_throw; apply: eqit_throw.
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
case: (extern_supported_all args rets) => /=; last first.
- by rewrite /iassert /= !bind_throw; apply: lutt_throw.
rewrite /iassert /= !bind_ret_l /=.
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

(* ========================================================================== *)
(* 2-4. Stack semantics: signature, cast, deref, core, writeback              *)
(* ========================================================================== *)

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

(* LEMA: Si dos listas de argumentos son similares (values_uincl) y puedo
         convertir la primera a la firma de entrada de stack, entonces puedo
         convertir la segunda a la misma firma.  La firma de entrada de stack
         nunca tiene arreglos: viajan como punteros. *)
Lemma sem_syscall_castP o vargs vargs' t :
  values_uincl vargs vargs' ->
  sem_syscall_cast o vargs = ok t ->
  sem_syscall_cast o vargs' = ok t.
Proof.
  have hnoarr : forall o, all is_not_carr (sc_in_s o).
  { case => [ws n | name args rets] //=.
    elim: args => //= t0 args ih; case: t0 => //=; exact: ih. }
  move=> hu hc.
  exact: vuincl_sopn (hnoarr o) hu hc.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Entrada de RandomBytes: el evento [Rnd] solo necesita la longitud. *)
Definition exec_getrandom_s_deref (m : mem) (_ : pointer * pointer) : exec (seq wseq) :=
  ok [::].

(* Entrada de ExternFun: serializa los argumentos; los arreglos se leen de
   memoria. *)
Definition exec_extern_s_deref m name args rets
  (a : sem_tuple (sc_in_s (ExternFun name args rets))) : exec (seq wseq) :=
  deref_vals m (extern_inputs rets args)
    (extern_input_values rets (list_ltuple a)).

(* Desreferencia los argumentos de una syscall para el oraculo.  Es el unico
   paso que necesita memoria: los arreglos del stack son punteros. *)
Definition sem_syscall_s_deref (m : mem) o :
  sem_tuple (sc_in_s o) -> exec (seq wseq) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_deref m
  | ExternFun name args rets => fun a => exec_extern_s_deref m a
  end.
Arguments sem_syscall_s_deref : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

(* Writeback: RandomBytes escribe los bytes en memoria; ExternFun solo valida
   la respuesta del oraculo. *)

(* SEMANTICA: La semántica de RandomBytes *)
Definition exec_getrandom_s_core
  (args : pointer * pointer) : itree E (seq u8) :=
  trigger (Rnd (wunsigned args.2)).

(* SEMANTICA: La semántica de las funciones externas *)
Definition exec_externfun_s_core name args args_bss rets :
  itree E (syscall_ans (ExternFun name args rets)) :=
  iassert (extern_supported_all args rets) ErrType;;
  trigger (Ext name args_bss).

(* SEMANTICA (importante): La semántica de todas las syscalls: RandomBytes, ... 
                           Notar que su tipo de retorno es bytes o los valores
                           crudos del oraculo en el caso externo. *)
Definition sem_syscall args_bss o :
  sem_tuple (sc_in_s o) ->
  itree E (syscall_ans o) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_core
  | ExternFun name args rets =>
      fun _ => exec_externfun_s_core name args args_bss rets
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

Definition nth_value (i : nat) (vs : values) : value :=
  nth (Vword (wrepr Uptr 0)) vs i.

(* Writeback: words are decoded; arrays are written to the output argument
   (positional convention: the k-th array result goes to argument k) and the
   stack value is that pointer. *)
Fixpoint store_extern_rets (rets : seq atype) (k : nat)
  (av : values) (bss : seq wseq) (m : mem) : exec (mem * values) :=
  match rets, bss with
  | [::], [::] => ok (m, [::])
  | t :: ts, bs :: bss' =>
      match t with
      | aarr ws len =>
          let pv := nth_value k av in
          Let p := to_pointer pv in
          Let m' := fill_mem m p bs in
          Let: (m'', vs) := store_extern_rets ts (S k) av bss' m' in
          ok (m'', Vword p :: vs)
      | _ =>
          Let v := val_of_wseq (eval_atype t) bs in
          Let: (m'', vs) := store_extern_rets ts k av bss' m in
          ok (m'', v :: vs)
      end
  | _, _ => type_error
  end.

Lemma type_error_ok t (x : t) : @type_error t = ok x -> False.
Proof. by move=> h; move: h; rewrite /type_error. Qed.

(* Decomposition of [store_extern_rets] at an array head. *)
Lemma store_extern_rets_arr (ws : wsize) (len : Z) ts k av bs bss' m m' vs :
  store_extern_rets (aarr ws len :: ts) k av (bs :: bss') m = ok (m', vs) ->
  exists p m'' vs',
    to_pointer (nth_value k av) = ok p /\
    fill_mem m p bs = ok m'' /\
    store_extern_rets ts (S k) av bss' m'' = ok (m', vs') /\
    vs = Vword p :: vs'.
Proof.
  move=> hrec.
  change ((Let p := to_pointer (nth_value k av) in
            Let m' := fill_mem m p bs in
            Let: (m'', vs) := store_extern_rets ts (S k) av bss' m' in
            ok (m'', Vword p :: vs)) = ok (m', vs)) in hrec.
  move: hrec; t_xrbindP=> p hp mfill hfill [m'' vs'] hrec' hfin.
  inversion hfin; subst. clear hfin.
  by exists p, mfill, vs'; split.
Qed.

Lemma val_of_wseq_is_defined (t : ctype) bs v :
  val_of_wseq t bs = ok v -> is_defined v = true.
Proof.
  case: t => [| |n|ws] /=.
  - by move=> h; rewrite /val_of_wseq /= in h.
  - by move=> h; rewrite /val_of_wseq /= in h.
  - rewrite /val_of_wseq /=; case: (WArray.fill n bs) => [a|e] //=.
    by move=> h; apply ok_inj in h; subst v.
  - rewrite /val_of_wseq /=; case: (assert _ _) => [u|e] //=.
    by move=> h; apply ok_inj in h; subst v.
Qed.

(* Decomposition of [store_extern_rets] at a word head. *)
Lemma store_extern_rets_word (ws : wsize) ts k av bs bss' m m' vs v :
  val_of_wseq (eval_atype (aword ws)) bs = ok v ->
  store_extern_rets (aword ws :: ts) k av (bs :: bss') m = ok (m', vs) ->
  exists vs', store_extern_rets ts k av bss' m = ok (m', vs') /\ vs = v :: vs'.
Proof.
  move=> hv hrec.
  change ((Let v := val_of_wseq (eval_atype (aword ws)) bs in
            Let: (m'', vs') := store_extern_rets ts k av bss' m in
            ok (m'', v :: vs')) = ok (m', vs)) in hrec.
  move: hrec. rewrite hv /=.
  case htl: (store_extern_rets ts k av bss' m) => [[m'' vs']|e].
  - rewrite /=. move=> h. have h' := ok_inj h.
    case: h' => [hm hvs].
    subst m'. subst vs.
    by exists vs'.
  - by move=> h; discriminate h.
Qed.

(* [store_extern_rets] produces defined values whose types are the stack view of
   the result signature. *)
Lemma store_extern_rets_types rets k av bss m m' vs :
  store_extern_rets rets k av bss m = ok (m', vs) ->
  all is_defined vs /\
  [seq type_of_val v | v <- vs] = [seq eval_atype (atype_to_reg t) | t <- rets].
Proof.
  move: bss k av m m' vs.
  elim: rets => [|t ts ih].
  - move=> bss k av m m' vs.
    case: bss => [|bs bss'].
    + move=> /= h. inversion h; subst. split=> //.
    + by move=> h; rewrite /store_extern_rets /= in h; move: h; rewrite /type_error.
  - move=> bss k av m m' vs.
    case: bss => [|bs bss'].
    + by move=> h; rewrite /store_extern_rets /= in h; move: h; rewrite /type_error.
    + move=> /=. case: t => [| |ws len|ws] /=.
      * by move=> h; rewrite /store_extern_rets /= in h; move: h; rewrite /type_error.
      * by move=> h; rewrite /store_extern_rets /= in h; move: h; rewrite /type_error.
      * (* aarr *) move=> h.
        destruct (@store_extern_rets_arr ws len ts k av bs bss' m m' vs h)
          as [p [mfill [vs' [hp [hfill [hrec hvs]]]]]].
        subst vs.
        have [hdef hty] := ih bss' (S k) av mfill m' vs' hrec.
        split.
        -- by rewrite /= hdef.
        -- by rewrite /= hty.
      * (* aword *) move=> h.
        move: h; t_xrbindP=> v hv hvval [m'' vs'] hrec hfin /=.
        subst v.
        inversion hfin; subst. clear hfin.
        have [hdef hty] := ih bss' k av m m' vs' hrec.
        split.
        ++ by rewrite /= hdef.
        ++ by rewrite /= hty.
Qed.

Lemma truncate_val_type_id t v :
  is_defined v -> type_of_val v = t -> truncate_val t v = ok v.
Proof.
  case: v => [b|z|len a|ws w|t0 u] //=.
  - by move=> _ <-.
  - by move=> _ <-.
  - by move=> _ <-; rewrite /truncate_val /= WArray.castK.
  by move=> _ <-; rewrite /truncate_val /= truncate_word_u.
Qed.

Lemma truncate_vals_type_id tys vs :
  all is_defined vs -> [seq type_of_val v | v <- vs] = tys ->
  truncate_vals tys vs = ok vs.
Proof.
  elim: tys vs => [|t ts ih] [|v vs] //=.
  move=> /andP [] hv hvs [<- h] /=.
  have hrec := ih vs hvs h.
  by rewrite (@truncate_val_type_id (type_of_val v) v hv erefl) hrec /=.
Qed.

Lemma list_ltuple_vals_to_tuple tys vs :
  all is_defined vs -> [seq type_of_val v | v <- vs] = tys ->
  exists t, vals_to_tuple tys vs = ok t /\ list_ltuple t = vs.
Proof.
  move=> hdef hty.
  have htr := @truncate_vals_type_id tys vs hdef hty.
  by have [t [hvt hlt]] := vals_to_tuple_truncate htr; exists t.
Qed.

Definition exec_externfun_s_store name args rets
  (m : mem)
  (a : sem_tuple (sc_in_s (ExternFun name args rets)))
  rets_bss
  : exec (mem * sem_tuple (sc_out_s (ExternFun name args rets))) :=
  let tout := sc_out_s (ExternFun name args rets) in
  let av := list_ltuple a in
  Let: (m', vs) := store_extern_rets rets 0 av rets_bss m in
  Let t := vals_to_tuple tout vs in
  ok (m', t).

(* The [list_ltuple] returned by [exec_externfun_s_store] is exactly the value
   sequence produced by [store_extern_rets]. *)
Lemma sc_out_s_extern name args rets :
  sc_out_s (ExternFun name args rets) =
  [seq eval_atype (atype_to_reg t) | t <- rets].
Proof. by rewrite /sc_out_s /syscall_sig_s /= -map_comp. Qed.

Lemma exec_externfun_s_store_ltuple name args rets m
    (a : sem_tuple (sc_in_s (ExternFun name args rets))) rets_bss m' vs t :
  store_extern_rets rets 0 (list_ltuple a) rets_bss m = ok (m', vs) ->
  vals_to_tuple (sc_out_s (ExternFun name args rets)) vs = ok t ->
  @list_ltuple (sc_out_s (ExternFun name args rets)) t = vs.
Proof.
  move=> hstore hvt.
  have [hdef hty] := store_extern_rets_types hstore.
  have hty' : [seq type_of_val v | v <- vs] =
              sc_out_s (ExternFun name args rets).
  { rewrite sc_out_s_extern. exact: hty. }
  have [t' [hvt' hlt']] :=
    @list_ltuple_vals_to_tuple (sc_out_s (ExternFun name args rets)) vs hdef hty'.
  rewrite hvt' in hvt. apply ok_inj in hvt. subst t'.
  exact hlt'.
Qed.

(* Aplica la escritura en memoria para cada syscall. *)
Definition sem_syscall_store o :
  mem ->
  sem_tuple (sc_in_s o) ->
  syscall_ans o ->
  exec (mem * sem_tuple (sc_out_s o)) :=
  match o with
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
  args_bss <- iresult (sem_syscall_s_deref m o args);;
  ans <- sem_syscall args_bss o args;;
  '(m', t) <- iresult (sem_syscall_store o m args ans);;
  Ret (m', list_ltuple t).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

Lemma mem_equiv_refl m : mem_equiv m m.
Proof.
  split; first by constructor; reflexivity.
  by move=> al p ws.
Qed.

Lemma mem_equiv_trans m1 m2 m3 :
  mem_equiv m1 m2 -> mem_equiv m2 m3 -> mem_equiv m1 m3.
Proof.
  move=> [h1 h2] [h3 h4]; split.
  - exact: stack_stable_trans h1 h3.
  - move=> al p ws. by rewrite h2 h4.
Qed.

Lemma store_extern_rets_mem_equiv rets idx av bss mem0 mem1 vals :
  store_extern_rets rets idx av bss mem0 = ok (mem1, vals) ->
  mem_equiv mem0 mem1.
Proof.
  move: bss idx mem0 mem1 vals.
  elim: rets => [|t ts ih].
  - move=> bss idx mem0 mem1 vals.
    case: bss => [|bs bss'].
    + move=> /= h.
      inversion h; subst.
      exact: mem_equiv_refl.
    + move=> /=. done.
  - move=> bss idx mem0 mem1 vals.
    case: bss => [|bs bss'].
    + move=> /=. done.
    + move=> /=.
      case: t => [| |ws len|ws] /=.
      * by move=> h.
      * by move=> h.
      * t_xrbindP=> p hp mem_fill hfill [mem2 vals2] hrec hfinal.
        inversion hfinal; subst.
        have hfill1 := fill_mem_stack_stable hfill.
        have hfill2 := fill_mem_validw_eq hfill.
        have [hrec1 hrec2] := ih bss' (S idx) mem_fill mem1 vals2 hrec.
        split.
        -- exact: stack_stable_trans hfill1 hrec1.
        -- move=> al p' ws'. by rewrite hfill2 hrec2.
      * t_xrbindP=> v hv hvval [mem2 vals2] hrec hfinal /=.
        inversion hfinal; subst.
        have [hrec1 hrec2] := ih bss' idx mem0 mem1 vals2 hrec.
        split; first exact: hrec1.
        by move=> al p' ws'; rewrite hrec2.
Qed.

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
- rewrite /exec_externfun_s_store.
  t_xrbindP=> z hstore /=.
  move: hstore; case: z => [m' vs] hstore /=.
  t_xrbindP=> t hvt hfinal.
  inversion hfinal; subst.
  exact: store_extern_rets_mem_equiv hstore.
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
move=> bss _ <-.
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
move=> bss _.
apply: lutt_bind; first exact: lutt_true.
move=> ans _.
apply: (lutt_bind (R := fun r => mem_equiv m r.1)).
- by apply: lutt_iresult => // r /sem_syscall_storeS.
by move=> [m1 t] h; apply/lutt_Ret'/h.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

End StackSyscall.

(* ========================================================================== *)
(* 5. Source/stack bridge lemmas                                              *)
(* ========================================================================== *)

Arguments sem_syscall {pd} args_bss o _.
Arguments sem_syscall_s_deref {pd} m o _.
Arguments sem_syscall_store {pd} o _ _ _.

Section StackSyscallU.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

Context
  {pd : PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).

(* -------------------------------------------------------------------------- *)
(* Cast lemmas for stack inputs                                              *)

(* El cast de una tupla ya canonica de palabras es la identidad. *)
Lemma sem_syscall_cast_ltuple o (a : sem_tuple (sc_in_s o)) :
  all is_cword (sc_in_s o) ->
  sem_syscall_cast o (list_ltuple a) = ok a.
Proof.
  by move=> h; rewrite /sem_syscall_cast; apply: sem_tuple_of_values_ltuple_cword.
Qed.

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

Lemma sem_syscall_cast_ltuple_truncate o vs' (a : sem_tuple (sc_in_s o)) :
  all is_cword (sc_in_s o) ->
  truncate_vals (sc_in_s o) vs' = ok (list_ltuple a) ->
  sem_syscall_cast o vs' = ok a.
Proof.
  move=> hc htr.
  refine (@sem_syscall_cast_truncate o
            (list_ltuple (ts:=sc_in_s o) a) vs'
            (list_ltuple (ts:=sc_in_s o) a) a _ _ _).
  - exact: (truncate_vals_idem htr).
  - exact htr.
  - by apply: sem_syscall_cast_ltuple hc.
Qed.

(* Puente fuente/stack para RandomBytes: el arreglo producido en la fuente
   se corresponde con la memoria stack llenada por el oraculo. *)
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
rewrite !bind_ret_l /= /exec_getrandom_s_core /=.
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

(* Relacion entre la vista fuente (arreglos como valores) y la vista stack
   (arreglos como punteros + memoria).  Se expresa como igualdad de los bytes
   que ve el oraculo: esa es la hipotesis que descarga el llamador. *)
Definition extern_args_match name args rets (m : mem) (vargs : values)
  (a : sem_tuple (sc_in_s (ExternFun name args rets))) : Prop :=
  exists args_bss,
    encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                (extern_input_values rets vargs) = ok args_bss /\
    deref_vals m (extern_inputs rets args)
                (extern_input_values rets (list_ltuple a)) = ok args_bss.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)

End StackSyscallU.
