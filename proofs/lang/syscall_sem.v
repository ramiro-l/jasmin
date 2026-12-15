(* Semántica de las syscalls como eventos de ITree.

   La semántica del lenguaje fuente ([uprog]) se define directamente.  La de
   [sprog] se define como [Copn] o [Ccall]: cast de los argumentos, cómputo
   puro y writeback.

   Las funciones externas ([ExternFun]) se modelan con el evento [Ext]: se
   serializan los argumentos, se dispara el evento y se decodifica la
   respuesta del oráculo a la firma de salida.  Solo se soportan palabras y
   arreglos ([extern_supported_all]).  En stack los arreglos viajan como
   punteros y los resultados arreglo se escriben posicionalmente: el
   resultado k se vuelca en la memoria apuntada por el argumento k (ver
   [store_extern_rets]).

   Estructura del archivo:
     1. semántica fuente ([uprog]);
     2. semántica stack ([sprog]): firma y cast, desreferencia, núcleo,
        writeback y ejecución completa;
     3. lemas puente fuente/stack. *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq ssralg eqtype.
From Coq Require Import ZArith Lia.

From ITree Require Import Basics ITree ITreeFacts Exception.
Import Basics.Monads.

Require Export utils syscall wsize word type low_memory sem_type values wseq.
Require Import it_sems_core_defs core_logics.
Require Import xrutt xrutt_facts rutt_extras.

Local Open Scope Z_scope.

Import MonadNotation ITreeNotations.
Local Open Scope monad_scope.

(* -------------------------------------------------------------------------- *)
(* Inyección de los eventos de syscall                                        *)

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
(* 1. Semántica fuente                                                        *)
(* ========================================================================== *)

Section SourceSysCall.

Context
  {pd : PointerData}
.

Notation E := (ErrEvent +' (RndEvent +' ExtEvent)).

Implicit Types
  (len : Z)
  (vs : values)
.

(* -------------------------------------------------------------------------- *)
(* Definiciones                                                               *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Firma                                                                      *)

(* FUN: Tipos de entrada y salida de las syscalls en la fuente. *)
Definition sc_in_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tin)].

Definition sc_out_u o :=
  [seq eval_atype t | t <- (syscall_sig_u o).(scs_tout)].

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Semántica                                                                  *)

(* SEMANTICA: RandomBytes. *)
Definition exec_getrandom_u len vs : itree E values :=
  iassert (if vs is [:: v] then is_ok (to_arr len v) else false) ErrType;;
  bs <- trigger (Rnd len);;
  a <- iresult (WArray.fill len bs);;
  Ret [:: Varr a].

(* SEMANTICA: Funciones externas.                                             *)
(* Nota:      Los arreglos no inicializados fallan en [encode_vals].          *)
Definition exec_externfun_u name args rets vs : itree E values :=
  iassert (extern_supported_all args rets) ErrType;;
  args_bss <- iresult
    (encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                 (extern_input_values rets vs));;
  rets_bss <- trigger (Ext name args_bss);;
  iresult (vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss).

(* SEMANTICA: Todas las syscalls.  Devuelve la memoria (sin cambios) y los
              valores. *)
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

(* -------------------------------------------------------------------------- *)
(* Propiedades                                                                *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Compatibilidad con [values_uincl]                                          *)

(* PROP: Dos resultados son equivalentes si tienen la misma memoria y sus
         valores de salida están relacionados por [values_uincl]. *)
Definition sc_res_uincl (r1 r2 : mem * values) : Prop :=
  let '(m1, vres1) := r1 in
  let '(m2, vres2) := r2 in
  m1 = m2 /\ values_uincl vres1 vres2.

(* LEMA: Si los argumentos son similares, entonces los resultados también.
         Se usa [lxeutt]: si el lado izquierdo falla, el derecho no tiene por
         qué fallar igual. *)
Lemma exec_getrandom_uP m ws n vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m (RandomBytes ws n) vargs)
    (exec_syscall_u m (RandomBytes ws n) vargs').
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

(* LEMA: Ídem para las funciones externas.  El lado fuente puede fallar antes
         que el stack (por ejemplo, en [encode_vals]). *)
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
have hu' : values_uincl (extern_input_values rets vargs)
                        (extern_input_values rets vargs')
  by apply: Forall2_drop.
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

(* LEMA: Si los argumentos son similares, entonces los resultados también. *)
Lemma exec_syscallPu m o vargs vargs' :
  values_uincl vargs vargs' ->
  lxeutt sc_res_uincl
    (exec_syscall_u m o vargs)
    (exec_syscall_u m o vargs').
Proof.
move=> hu; case: o => [ws n | name args rets].
- exact: exec_getrandom_uP hu.
- exact: exec_externfun_uP hu.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Equivalencia de memoria                                                    *)

(* PROP: Dos memorias son equivalentes si
         - tienen la misma estructura de pila, y
         - tienen la misma validez: para todo acceso (alineación, puntero,
           tamaño), [validw m1] y [validw m2] dan el mismo resultado. *)
Definition mem_equiv m1 m2 := stack_stable m1 m2 /\ validw m1 =3 validw m2.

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

(* LEMA: RandomBytes no modifica la memoria. *)
Lemma exec_getrandom_uS m ws n vargs :
  lutt_eT
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_u m (RandomBytes ws n) vargs).
Proof.
rewrite /exec_syscall_u.
apply: lutt_bind; first exact: lutt_true.
by move=> ? _; apply/lutt_Ret'.
Qed.

(* LEMA: Las funciones externas no modifican la memoria en la fuente. *)
Lemma exec_externfun_uS m name args rets vargs :
  lutt_eT
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_u m (ExternFun name args rets) vargs).
Proof.
rewrite /exec_syscall_u.
apply: lutt_bind; first exact: lutt_true.
by move=> ? _; apply/lutt_Ret'.
Qed.

(* LEMA (importante): La memoria resultante de ejecutar la syscall es
                      equivalente a la original. *)
Lemma exec_syscallSu m o vargs :
  lutt_eT
    (fun '(m', _) => mem_equiv m m')
    (exec_syscall_u m o vargs).
Proof.
case: o => [ws n | name args rets].
- exact: exec_getrandom_uS.
- exact: exec_externfun_uS.
Qed.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Tipado del resultado                                                       *)

(* LEMA: El resultado de RandomBytes ya está truncado a la firma. *)
Lemma exec_getrandom_u_typed_res m ws n vs :
  lutt_eT
    (fun '(_, vs') => truncate_vals (sc_out_u (RandomBytes ws n)) vs' = ok vs')
    (exec_syscall_u m (RandomBytes ws n) vs).
Proof.
rewrite /exec_syscall_u.
apply: (lutt_bind (R := fun vs' =>
          truncate_vals (sc_out_u (RandomBytes ws n)) vs' = ok vs'));
  last by move=> vs' hvs; apply/lutt_Ret'.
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

(* LEMA: El resultado de las funciones externas ya está truncado a la firma. *)
Lemma exec_externfun_u_typed_res m name args rets vs :
  lutt_eT
    (fun '(_, vs') =>
       truncate_vals (sc_out_u (ExternFun name args rets)) vs' = ok vs')
    (exec_syscall_u m (ExternFun name args rets) vs).
Proof.
rewrite /exec_syscall_u.
apply: (lutt_bind (R := fun vs' =>
          truncate_vals (sc_out_u (ExternFun name args rets)) vs' = ok vs'));
  last by move=> vs' hvs; apply/lutt_Ret'.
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

(* LEMA (importante): El resultado de la syscall tiene el tipo de la firma de
                      salida. *)
Lemma exec_syscall_u_typed_res m o vs :
  lutt_eT
    (fun '(_, vs') => truncate_vals (sc_out_u o) vs' = ok vs')
    (exec_syscall_u m o vs).
Proof.
case: o => [ws n | name args rets].
- exact: exec_getrandom_u_typed_res.
- exact: exec_externfun_u_typed_res.
Qed.

End SourceSysCall.

(* ========================================================================== *)
(* 2. Semántica stack                                                         *)
(* ========================================================================== *)

Section StackSyscall.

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

(* -------------------------------------------------------------------------- *)
(* Definiciones                                                               *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Firma y cast de los argumentos                                             *)

(* FUN: Vista stack de la firma (los arreglos viajan como punteros). *)
Definition sc_in_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tin)].

Definition sc_out_s o :=
  [seq eval_atype t | t <- (syscall_sig_s o).(scs_tout)].

(* FUN: Convierte los argumentos a los tipos de la firma.  Es exactamente
        [sem_tuple_of_values]:
        - revisa el largo de los argumentos,
        - revisa que los tipos de los argumentos sean correctos,
        - devuelve la tupla si todo es correcto, y si no un error.
        Ejemplos:
          sem_tuple [int, int]                          ==>  N x N
          sem_tuple_of_values [int, bool] [1, true]     ==>  ok (1, true)
          sem_tuple_of_values [int, int ] [1, true]     ==>  error *)
Definition sem_syscall_cast o : values -> exec (sem_tuple (sc_in_s o)) :=
  sem_tuple_of_values (sc_in_s o).

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Desreferencia de los argumentos                                            *)

(* FUN: Entrada de RandomBytes: el evento [Rnd] solo necesita la longitud. *)
Definition exec_getrandom_s_deref m (_ : pointer * pointer) : exec (seq wseq) :=
  ok [::].

(* FUN: Entrada de las funciones externas: serializa los argumentos que no son
        salidas; los arreglos se leen de memoria. *)
Definition exec_externfun_s_deref m name args rets
  (a : sem_tuple (sc_in_s (ExternFun name args rets))) : exec (seq wseq) :=
  deref_vals m (extern_inputs rets args)
    (extern_input_values rets (list_ltuple a)).

(* FUN: Desreferencia los argumentos de una syscall para el oráculo.  Es el
        único paso previo al evento que necesita la memoria: en stack los
        arreglos son punteros. *)
Definition sem_syscall_s_deref m o :
  sem_tuple (sc_in_s o) -> exec (seq wseq) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_deref m
  | ExternFun name args rets => @exec_externfun_s_deref m name args rets
  end.
Arguments sem_syscall_s_deref : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Núcleo                                                                     *)

(* SEMANTICA: RandomBytes. *)
Definition exec_getrandom_s_core
  (args : pointer * pointer) : itree E (seq u8) :=
  trigger (Rnd (wunsigned args.2)).

(* SEMANTICA: Funciones externas. *)
Definition exec_externfun_s_core name args rets args_bss :
  itree E (syscall_ans (ExternFun name args rets)) :=
  iassert (extern_supported_all args rets) ErrType;;
  trigger (Ext name args_bss).

(* SEMANTICA (importante): Todas las syscalls.  Devuelve la respuesta cruda
                           del oráculo ([syscall_ans]). *)
Definition sem_syscall args_bss o :
  sem_tuple (sc_in_s o) ->
  itree E (syscall_ans o) :=
  match o with
  | RandomBytes _ _ => exec_getrandom_s_core
  | ExternFun name args rets =>
      fun _ => exec_externfun_s_core name args rets args_bss
  end.
Arguments sem_syscall : clear implicits.

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Writeback                                                                  *)

(* FUN: Escribe los bytes generados en la dirección indicada. *)
Definition exec_getrandom_s_store
  (m : mem)
  (args : pointer * pointer)
  (bytes : seq u8) :
  exec (mem * pointer) :=
  Let m' := fill_mem m args.1 bytes in
  ok (m', args.1).

(* FUN: i-ésimo valor de la lista (con un valor por defecto). *)
Definition nth_value (i : nat) (vs : values) : value :=
  nth (Vword (wrepr Uptr 0)) vs i.

(* FUN: Decodifica la respuesta del oráculo.  Las palabras se decodifican; los
        arreglos se escriben en el argumento de salida correspondiente
        (convención posicional: el k-ésimo resultado arreglo va al argumento
        k) y el valor stack es ese puntero. *)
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

(* FUN: Writeback de las funciones externas: [store_extern_rets] y
        reconstrucción de la tupla de salida. *)
Definition exec_externfun_s_store name args rets
  (m : mem)
  (a : sem_tuple (sc_in_s (ExternFun name args rets)))
  rets_bss
  : exec (mem * sem_tuple (sc_out_s (ExternFun name args rets))) :=
  let tout := sc_out_s (ExternFun name args rets) in
  let av := list_ltuple a in
  Let: (m', vs) := store_extern_rets rets 0 av rets_bss m in
  Let t := sem_tuple_of_values tout vs in
  ok (m', t).

(* FUN: Aplica el writeback de cada syscall. *)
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
(* Ejecución completa                                                         *)

(* SEMANTICA (importante): Ejecución completa de una syscall en stack:
                           - convierte los argumentos (cast),
                           - los desreferencia para el oráculo,
                           - ejecuta el núcleo (dispara el evento),
                           - hace el writeback y devuelve la nueva memoria
                             junto con los valores. *)
Definition exec_syscall_s m o vs : itree E (mem * values) :=
  args <- iresult (sem_syscall_cast o vs);;
  args_bss <- iresult (sem_syscall_s_deref m o args);;
  ans <- sem_syscall args_bss o args;;
  '(m', t) <- iresult (sem_syscall_store o m args ans);;
  Ret (m', list_ltuple t).

(* -------------------------------------------------------------------------- *)
(* Propiedades                                                                *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Firma y cast de los argumentos                                             *)

(* LEMA: Firma de salida stack de una función externa. *)
Lemma sc_out_s_extern name args rets :
  sc_out_s (ExternFun name args rets) =
  [seq eval_atype (atype_to_reg t) | t <- rets].
Proof. by rewrite /sc_out_s /syscall_sig_s /= -map_comp. Qed.

(* LEMA: La firma de entrada stack no tiene arreglos: viajan como punteros. *)
Lemma syscall_sig_s_noarr o : all is_not_carr (sc_in_s o).
Proof.
case: o => [ws n | name args rets] //=.
elim: args => //= t args ih; case: t => //=; exact: ih.
Qed.

(* LEMA: Si dos listas de argumentos son similares ([values_uincl]) y la
         primera se convierte a la firma de entrada, la segunda se convierte
         al mismo resultado. *)
Lemma sem_syscall_castP o vargs vargs' t :
  values_uincl vargs vargs' ->
  sem_syscall_cast o vargs = ok t ->
  sem_syscall_cast o vargs' = ok t.
Proof. exact: vuincl_sopn (syscall_sig_s_noarr o). Qed.

(* LEMA: El cast solo mira la truncación canónica de los argumentos. *)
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

(* LEMA: El cast de una tupla ya canónica de palabras es la identidad. *)
Lemma sem_syscall_cast_ltuple o (a : sem_tuple (sc_in_s o)) :
  all is_cword (sc_in_s o) ->
  sem_syscall_cast o (list_ltuple a) = ok a.
Proof.
by move=> h; rewrite /sem_syscall_cast; apply: sem_tuple_of_values_ltuple_cword.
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

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* Compatibilidad con [values_uincl]                                          *)

(* LEMA: Si dos listas de argumentos son similares, ejecutar la syscall con
         cualquiera de ellas produce exactamente el mismo resultado. *)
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

(* LEMA (importante): Si dos listas de argumentos son similares, ejecutar la
                      syscall con ellas produce resultados bisimilares. *)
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
(* Equivalencia de memoria                                                    *)

(* LEMA: El writeback de RandomBytes preserva [mem_equiv]. *)
Lemma exec_getrandom_s_storeS m args bytes r :
  exec_getrandom_s_store m args bytes = ok r ->
  mem_equiv m r.1.
Proof.
rewrite /exec_getrandom_s_store; t_xrbindP => m' hfill <- /=.
split; first exact: fill_mem_stack_stable hfill.
exact: fill_mem_validw_eq hfill.
Qed.

(* LEMA: [store_extern_rets] solo hace [fill_mem], así que preserva
         [mem_equiv]. *)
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

(* LEMA: El writeback de las funciones externas preserva [mem_equiv]. *)
Lemma exec_externfun_s_storeS name args rets m
    (a : sem_tuple (sc_in_s (ExternFun name args rets))) rets_bss r :
  exec_externfun_s_store m a rets_bss = ok r ->
  mem_equiv m r.1.
Proof.
rewrite /exec_externfun_s_store.
t_xrbindP=> z hstore /=.
move: hstore; case: z => [m' vs] hstore /=.
t_xrbindP=> t hvt hfinal.
inversion hfinal; subst.
exact: store_extern_rets_mem_equiv hstore.
Qed.

(* LEMA: Si el writeback tiene éxito, la memoria resultante es equivalente a
         la original. *)
Lemma sem_syscall_storeS o m args ans r :
  sem_syscall_store o m args ans = ok r ->
  mem_equiv m r.1.
Proof.
case: o args ans r => [ws n | name args rets] /= a ans r.
- exact: exec_getrandom_s_storeS.
- exact: exec_externfun_s_storeS.
Qed.

(* LEMA (importante): La memoria resultante de ejecutar la syscall es
                      equivalente a la original. *)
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
(* Tipado del resultado                                                       *)

(* LEMA: Descomposición de [store_extern_rets] con un arreglo a la cabeza. *)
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

(* LEMA: Descomposición de [store_extern_rets] con una palabra a la cabeza. *)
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

(* LEMA: Inversa de [store_extern_rets_word]: componer una palabra decodificada
         con el resto del writeback. *)
Lemma store_extern_rets_word_cons (ws : wsize) ts k av bs bss m m' vs v :
val_of_wseq (eval_atype (aword ws)) bs = ok v ->
store_extern_rets ts k av bss m = ok (m', vs) ->
store_extern_rets (aword ws :: ts) k av (bs :: bss) m = ok (m', v :: vs).
Proof.
move=> hv hrec.
change ((Let v0 := val_of_wseq (eval_atype (aword ws)) bs in
          Let: (m'', vs'') := store_extern_rets ts k av bss m in
          ok (m'', v0 :: vs'')) = ok (m', v :: vs)).
rewrite hv /= hrec.
reflexivity.
Qed.


(* LEMA: [store_extern_rets] produce valores definidos cuyos tipos son la
         vista stack de la firma de salida. *)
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

(* LEMA: La tupla que devuelve [exec_externfun_s_store] es exactamente la
         lista de valores producida por [store_extern_rets]. *)
Lemma exec_externfun_s_store_ltuple name args rets m
    (a : sem_tuple (sc_in_s (ExternFun name args rets))) rets_bss m' vs t :
  store_extern_rets rets 0 (list_ltuple a) rets_bss m = ok (m', vs) ->
  sem_tuple_of_values (sc_out_s (ExternFun name args rets)) vs = ok t ->
  @list_ltuple (sc_out_s (ExternFun name args rets)) t = vs.
Proof.
move=> hstore hvt.
have [hdef hty] := store_extern_rets_types hstore.
have hty' : [seq type_of_val v | v <- vs] =
            sc_out_s (ExternFun name args rets).
{ rewrite sc_out_s_extern. exact: hty. }
have [t' [hvt' hlt']] :=
  @sem_tuple_of_values_typed (sc_out_s (ExternFun name args rets)) vs hdef hty'.
rewrite hvt' in hvt. apply ok_inj in hvt. subst t'.
exact hlt'.
Qed.

End StackSyscall.

Arguments sem_syscall {pd} args_bss o _.
Arguments sem_syscall_s_deref {pd} m o _.
Arguments sem_syscall_store {pd} o _ _ _.

(* ========================================================================== *)
(* 3. Puente fuente/stack                                                     *)
(* ========================================================================== *)

Section SourceStackSyscall.

Context
  {pd : PointerData}
.

(* -------------------------------------------------------------------------- *)
(* Definiciones                                                               *)

(* FUN: [nth_aarr rets i] es el i-ésimo resultado arreglo de la firma; sirve
        para enunciar el tamaño de la región que escribe la i-ésima salida
        posicional. *)
Fixpoint nth_aarr (rets : seq atype) (i : nat) : option atype :=
match rets with
| [::] => None
| t :: ts =>
    if is_aarr t then
      match i with O => Some t | S j => nth_aarr ts j end
    else nth_aarr ts i
end.


(* PROP: Relación entre un resultado de la fuente [v] y el de stack [v']
         según su tipo [t]: un arreglo es un puntero a memoria que contiene
         sus bytes ([value_in_mem]); una palabra es idéntica. *)
Definition extern_ret_rel m (t : atype) (v v' : value) : Prop :=
  if is_aarr t then value_in_mem m v v' else v' = v.

(* -------------------------------------------------------------------------- *)
(* Propiedades                                                                *)

(* - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -  *)
(* RandomBytes                                                                *)

(* LEMA: Puente fuente/stack para RandomBytes: el arreglo producido en la
         fuente se corresponde con la memoria stack llenada por el oráculo. *)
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
(* ExternFun                                                                  *)

(* LEMA: Si cada salida arreglo es un puntero con su región válida, el
         writeback no falla. *)
Lemma store_extern_rets_total rets k av bss m vs_src :
vals_of_wseqs [seq eval_atype t | t <- rets] bss = ok vs_src ->
(forall i w l, nth_aarr rets i = Some (aarr w l) ->
   exists p, to_pointer (nth_value (k + i) av) = ok p) ->
(forall i w l (p : pointer), nth_aarr rets i = Some (aarr w l) ->
   to_pointer (nth_value (k + i) av) = ok p ->
   forall z, 0 <= z < arr_size w l ->
     validw m Aligned ((p + wrepr Uptr z)%R) U8) ->
exists m' vs, store_extern_rets rets k av bss m = ok (m', vs).
Proof.
move: bss k av m vs_src.
elim: rets => [|t ts ih].
- move=> bss k av m vs_src.
  case: bss => [|bs bss'].
  + move=> /= h; inversion h; subst; by exists m, [::].
  + by move=> h; discriminate h.
- move=> bss k av m vs_src.
  case: bss => [|bs bss']; first by move=> h; discriminate h.
  move=> /=. case: t => [| |ws len|ws] /=.
  + by move=> h; discriminate h.
  + by move=> h; discriminate h.
  + (* aarr *)
    move=> hsrc hptr hvalid.
    move: hsrc; rewrite /vals_of_wseqs /=.
    t_xrbindP=> a arr hfill hval vs_tail hsrc' hvs.
    subst a. subst vs_src.
    have [p hp] := hptr O ws len erefl.
    have hvp : forall z, 0 <= z < arr_size ws len ->
        validw m Aligned ((p + wrepr Uptr z)%R) U8.
      by move=> z hz; exact: (hvalid O ws len p erefl hp z hz).
    have [mfill hfillm] := wseq.fill_fill_mem hvp hfill.
    have hptr' : forall i w l, nth_aarr ts i = Some (aarr w l) ->
        exists p, to_pointer (nth_value (S k + i) av) = ok p.
      move=> i w l hty.
      have [p' hp'] := hptr (S i) w l hty.
      by exists p'; rewrite addSnnS.
    have hvalid' : forall i w l (p0 : pointer), nth_aarr ts i = Some (aarr w l) ->
        to_pointer (nth_value (S k + i) av) = ok p0 ->
        forall z, 0 <= z < arr_size w l ->
          validw mfill Aligned ((p0 + wrepr Uptr z)%R) U8.
      move=> i w l p0 hty hp0 z hz.
      rewrite -(fill_mem_validw_eq hfillm).
      apply: (hvalid (S i) w l p0 hty _ z hz).
      by rewrite -addSnnS.
    have [m' [vs' hrec]] := ih bss' (S k) av mfill vs_tail hsrc' hptr' hvalid'.
    have hp0 : to_pointer (nth_value k av) = ok p
      by rewrite -(addn0 k); exact hp.
    have hgoal : store_extern_rets (aarr ws len :: ts) k av (bs :: bss') m
                 = ok (m', Vword p :: vs').
    { change ((Let p0 := to_pointer (nth_value k av) in
               Let m1 := fill_mem m p0 bs in
               Let: (m'', vs'') := store_extern_rets ts (S k) av bss' m1 in
               ok (m'', Vword p0 :: vs'')) = ok (m', Vword p :: vs')).
      by rewrite hp0 /= hfillm /= hrec. }
    by exists m', (Vword p :: vs').
  + (* aword *)
    move=> hsrc hptr hvalid.
    case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e].
    { have [vs_tail [hsrc' hvs]] :=
        @vals_of_wseqs_word ws (seq.map eval_atype ts) bs bss' v vs_src hval hsrc.
      have hptr' : forall i w l, nth_aarr ts i = Some (aarr w l) ->
          exists p, to_pointer (nth_value (k + i) av) = ok p.
        by move=> i w l hty; exact: (hptr i w l hty).
      have hvalid' : forall i w l (p : pointer), nth_aarr ts i = Some (aarr w l) ->
          to_pointer (nth_value (k + i) av) = ok p ->
          forall z, 0 <= z < arr_size w l ->
            validw m Aligned ((p + wrepr Uptr z)%R) U8.
        by move=> i w l p hty hp z hz; exact: (hvalid i w l p hty hp z hz).
      have [m' [vs' hrec]] := ih bss' k av m vs_tail hsrc' hptr' hvalid'.
      have hvseq : vs_src = v :: vs_tail by [].
      subst vs_src.
      have hgoal := store_extern_rets_word_cons (ws:=ws) (ts:=ts) (k:=k) (av:=av) (bs:=bs) (bss:=bss') (m:=m) (m':=m') (vs:=vs') (v:=v) hval hrec.
      by exists m', (v :: vs'). }
    { have herr := @vals_of_wseqs_aword_error ws ts bs bss' e hval.
      change (vals_of_wseqs [seq eval_atype t | t <- aword ws :: ts]
                            (bs :: bss') = ok vs_src) in hsrc.
      by rewrite herr in hsrc; discriminate hsrc. }
Qed.


(* LEMA: [store_extern_rets] solo escribe en los punteros de salida; si esas
         regiones son disjuntas de una región fija [(p,n)], los valores
         legibles ahí se preservan. *)
Lemma value_in_mem_store_rets rets k av bss m m' vs vs_src
  (p : pointer) (n : Z) (a : WArray.array n) :
(forall i wi li, nth_aarr rets i = Some (aarr wi li) -> 0 <= arr_size wi li) ->
(forall i wi li pi, nth_aarr rets i = Some (aarr wi li) ->
   to_pointer (nth_value (k + i) av) = ok pi ->
   memory_model.disjoint_zrange pi (arr_size wi li) p n) ->
vals_of_wseqs (seq.map eval_atype rets) bss = ok vs_src ->
value_in_mem m (Varr a) (Vword p) ->
store_extern_rets rets k av bss m = ok (m', vs) ->
value_in_mem m' (Varr a) (Vword p).
Proof.
move=> hpos hdisj hsrc hvim hrec.
move: hpos hdisj hsrc hvim hrec.
elim: rets bss k m m' vs vs_src => [|t ts ih].
- move=> [|bs bss'] k m m' vs vs_src hpos hdisj hsrc hvim hrec.
  + move: hrec => /= [<- _]. exact hvim.
  + by discriminate hsrc.
- move=> [|bs bss'] k m m' vs vs_src hpos hdisj hsrc hvim hrec.
  + by discriminate hsrc.
  + move: hpos hdisj hsrc hrec.
    case: t => [| |ws len|ws] hpos hdisj hsrc hrec.
    + by move: hsrc => /=.
    + by move: hsrc => /=.
    + (* aarr *)
      case hfill: (WArray.fill (arr_size ws len) bs) => [arr|e].
      - have [vs_tail [htl _]] :=
          @vals_of_wseqs_arr ws len (seq.map eval_atype ts) bs bss' arr vs_src hfill hsrc.
        move: hrec => /=.
        t_xrbindP=> p0 hptr mfill hfillm [m'' vs'] hrec' hfin.
        inversion hfin; subst m' vs.
        have hszs : Z.of_nat (size bs) = arr_size ws len
          by rewrite -(WArray.fill_size hfill)
               (Z2Nat.id (arr_size ws len) (hpos O ws len (erefl _))).
        have hpos' : forall i wi li, nth_aarr ts i = Some (aarr wi li) -> 0 <= arr_size wi li.
          by move=> i wi li hty; exact: (hpos (S i) wi li hty).
        have hdisj' : forall i wi li pi, nth_aarr ts i = Some (aarr wi li) ->
            to_pointer (nth_value (S k + i) av) = ok pi ->
            memory_model.disjoint_zrange pi (arr_size wi li) p n.
          move=> i wi li pi hty hp.
          have hp' : to_pointer (nth_value (k + S i) av) = ok pi by rewrite -addSnnS; exact hp.
          exact: (hdisj (S i) wi li pi hty hp').
        have hvim' : value_in_mem mfill (Varr a) (Vword p).
          move: hvim => [q [heq hread]]. inversion heq; subst q; clear heq.
          exists p; split=> //.
          move=> off w hget.
          have [hoff0 hoffn] := get_val_byte_bound (v := Varr a) hget.
          have hptr0 : to_pointer (nth_value (k + O) av) = ok p0.
          by rewrite -(addn0 k) in hptr; exact hptr.
          have hdq := hdisj O ws len p0 (erefl _) hptr0.
          have hdb := @disjoint_zrange_byte _ p0 (arr_size ws len) p n off hdq (conj hoff0 hoffn).
          rewrite -hszs in hdb.
          have hfd := fill_mem_disjoint hfillm Aligned hdb.
          by rewrite hfd; exact: (hread off w hget).
        exact: ih bss' (S k) mfill m'' vs' vs_tail hpos' hdisj' htl hvim' hrec'.
      - move: hsrc; rewrite /vals_of_wseqs /val_of_wseq /= hfill /=. discriminate.
    + (* aword *)
      case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e].
      - have [vs_tail [htl _]] :=
          @vals_of_wseqs_word ws (seq.map eval_atype ts) bs bss' v vs_src hval hsrc.
        have [vs'' [hrec' _]] :=
          @store_extern_rets_word _ ws ts k av bs bss' m m' vs v hval hrec.
        have hpos' : forall i wi li, nth_aarr ts i = Some (aarr wi li) -> 0 <= arr_size wi li.
          by move=> i wi li hty; exact: (hpos i wi li hty).
        have hdisj' : forall i wi li pi, nth_aarr ts i = Some (aarr wi li) ->
            to_pointer (nth_value (k + i) av) = ok pi ->
            memory_model.disjoint_zrange pi (arr_size wi li) p n.
          by move=> i wi li pi hty hp; exact: (hdisj i wi li pi hty hp).
        exact: ih bss' k m m' vs'' vs_tail hpos' hdisj' htl hvim hrec'.
      - change ((Let v := val_of_wseq (eval_atype (aword ws)) bs in
                  Let vs := vals_of_wseqs (seq.map eval_atype ts) bss' in
                  ok (v :: vs)) = ok vs_src) in hsrc.
        rewrite hval in hsrc. cbn in hsrc. discriminate hsrc.
Qed.


(* LEMA (importante): Relación principal del writeback: los valores de la
                      fuente y los de stack están relacionados por
                      [extern_ret_rel]. *)
Lemma store_extern_rets_vals rets k av bss m m' vs vs_src :
(forall i w l, nth_aarr rets i = Some (aarr w l) ->
   0 <= arr_size w l < wbase Uptr) ->
(forall i1 i2 p1 p2 w1 l1 w2 l2,
   (i1 < i2)%nat ->
   to_pointer (nth_value (k + i1) av) = ok p1 ->
   to_pointer (nth_value (k + i2) av) = ok p2 ->
   nth_aarr rets i1 = Some (aarr w1 l1) ->
   nth_aarr rets i2 = Some (aarr w2 l2) ->
   memory_model.disjoint_zrange p1 (arr_size w1 l1) p2 (arr_size w2 l2)) ->
vals_of_wseqs (seq.map eval_atype rets) bss = ok vs_src ->
store_extern_rets rets k av bss m = ok (m', vs) ->
Forall3 (extern_ret_rel m') rets vs_src vs.
Proof.
move=> hbound hdisj hsrc hrec.
move: hbound hdisj hsrc hrec.
elim: rets bss k m m' vs vs_src => [|t ts ih].
- move=> [|bs bss'] k m m' vs vs_src hbound hdisj hsrc hrec.
  + move: hsrc => /= [<-]. move: hrec => /= [<- <-]. constructor.
  + by discriminate hsrc.
- move=> [|bs bss'] k m m' vs vs_src hbound hdisj hsrc hrec.
  + by discriminate hsrc.
  + move: hbound hdisj hsrc hrec.
    case: t => [| |ws len|ws] hbound hdisj hsrc hrec.
    + by move: hsrc => /=.
    + by move: hsrc => /=.
    + (* aarr *)
      case hfill: (WArray.fill (arr_size ws len) bs) => [arr|e].
      - have [vs_tail [htl hvs]] :=
          @vals_of_wseqs_arr ws len (seq.map eval_atype ts) bs bss' arr vs_src hfill hsrc.
        move: hrec => /=.
        t_xrbindP=> p0 hptr mfill hfillm [m'' vs'] hrec' hfin.
        inversion hfin; subst m' vs.
        have hbound' : forall i w l, nth_aarr ts i = Some (aarr w l) ->
            0 <= arr_size w l < wbase Uptr.
          by move=> i w l hty; exact: (hbound (S i) w l hty).
        have hdisj' : forall i1 i2 p1 p2 w1 l1 w2 l2,
            (i1 < i2)%nat ->
            to_pointer (nth_value (S k + i1) av) = ok p1 ->
            to_pointer (nth_value (S k + i2) av) = ok p2 ->
            nth_aarr ts i1 = Some (aarr w1 l1) ->
            nth_aarr ts i2 = Some (aarr w2 l2) ->
            memory_model.disjoint_zrange p1 (arr_size w1 l1) p2 (arr_size w2 l2).
          move=> i1 i2 p1 p2 w1 l1 w2 l2 hlt hp1 hp2 ht1 ht2.
          have hp1' : to_pointer (nth_value (k + S i1) av) = ok p1 by rewrite -addSnnS; exact hp1.
          have hp2' : to_pointer (nth_value (k + S i2) av) = ok p2 by rewrite -addSnnS; exact hp2.
          have hlt' : (S i1 < S i2)%nat by rewrite (ltnS i1.+1 i2); exact: hlt.
          exact: (hdisj (S i1) (S i2) p1 p2 w1 l1 w2 l2 hlt' hp1' hp2' ht1 ht2).
        have hrel' := ih bss' (S k) mfill m'' vs' vs_tail hbound' hdisj' htl hrec'.
        have [hb0 hbn] := hbound O ws len (erefl _).
        have hpos_p : forall i wi li, nth_aarr ts i = Some (aarr wi li) -> 0 <= arr_size wi li.
          by move=> i wi li hty; exact: (hbound (S i) wi li hty).1.
        have hv0 := @value_in_mem_fill _ m mfill (arr_size ws len) arr p0 bs hb0 hbn hfill hfillm.
        have hdisj_p : forall i wi li pi, nth_aarr ts i = Some (aarr wi li) ->
            to_pointer (nth_value (S k + i) av) = ok pi ->
            memory_model.disjoint_zrange pi (arr_size wi li) p0 (arr_size ws len).
          move=> i wi li pi hty hp.
          have hptr0 : to_pointer (nth_value (k + O) av) = ok p0.
          by rewrite -(addn0 k) in hptr; exact hptr.
          have hp' : to_pointer (nth_value (k + S i) av) = ok pi by rewrite -addSnnS; exact hp.
          have h0lt : (O < S i)%nat by rewrite (lt0n (S i)).
          have hbase := hdisj O (S i) p0 pi ws len wi li h0lt hptr0 hp' (erefl _) hty.
          exact: disjoint_zrange_sym hbase.
        rewrite hvs. constructor=> //. rewrite /extern_ret_rel /=.
        exact: (@value_in_mem_store_rets ts (S k) av bss' mfill m'' vs' vs_tail
                  p0 (arr_size ws len) arr hpos_p hdisj_p htl hv0 hrec').
      - move: hsrc; rewrite /vals_of_wseqs /val_of_wseq /= hfill /=. discriminate.
    + (* aword *)
      case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e].
      - have [vs_tail [htl hvs_src]] :=
          @vals_of_wseqs_word ws (seq.map eval_atype ts) bs bss' v vs_src hval hsrc.
        have [vs'' [hrec' hvs]] :=
          @store_extern_rets_word _ ws ts k av bs bss' m m' vs v hval hrec.
        have hbound' : forall i w l, nth_aarr ts i = Some (aarr w l) ->
            0 <= arr_size w l < wbase Uptr.
          by move=> i w l hty; exact: (hbound i w l hty).
        have hdisj' : forall i1 i2 p1 p2 w1 l1 w2 l2,
            (i1 < i2)%nat ->
            to_pointer (nth_value (k + i1) av) = ok p1 ->
            to_pointer (nth_value (k + i2) av) = ok p2 ->
            nth_aarr ts i1 = Some (aarr w1 l1) ->
            nth_aarr ts i2 = Some (aarr w2 l2) ->
            memory_model.disjoint_zrange p1 (arr_size w1 l1) p2 (arr_size w2 l2).
          by move=> i1 i2 p1 p2 w1 l1 w2 l2 hlt hp1 hp2 ht1 ht2;
             exact: (hdisj i1 i2 p1 p2 w1 l1 w2 l2 hlt hp1 hp2 ht1 ht2).
        have hrel' := ih bss' k m m' vs'' vs_tail hbound' hdisj' htl hrec'.
        rewrite hvs_src hvs. constructor=> //.
      - change ((Let v := val_of_wseq (eval_atype (aword ws)) bs in
                  Let vs := vals_of_wseqs (seq.map eval_atype ts) bss' in
                  ok (v :: vs)) = ok vs_src) in hsrc.
        rewrite hval in hsrc. cbn in hsrc. discriminate hsrc.
Qed.


(* LEMA (super importante): Puente fuente/stack para las funciones externas.
                           Las hipótesis son lo que descarga el llamador
                           (cast, desreferencia, totalidad del writeback,
                           tamaños y disjunción de las salidas). *)
Lemma exec_externfun_u_s m1 m2 name args rets vs1 vs2
  (a : sem_tuple (sc_in_s (ExternFun name args rets))) :
extern_supported_all args rets ->
sem_syscall_cast (ExternFun name args rets) vs2 = ok a ->
(forall bss,
   encode_vals (seq.map eval_atype (extern_inputs rets args))
               (extern_input_values rets vs1) = ok bss ->
   deref_vals m2 (extern_inputs rets args)
               (extern_input_values rets (list_ltuple a)) = ok bss) ->
(forall bss vs_src,
   vals_of_wseqs [seq eval_atype t | t <- rets] bss = ok vs_src ->
   exists m2' vs_stack,
     store_extern_rets rets 0 (list_ltuple a) bss m2 = ok (m2', vs_stack)) ->
(forall i w l, nth_aarr rets i = Some (aarr w l) ->
   0 <= arr_size w l < wbase Uptr) ->
(forall i1 i2 p1 p2 w1 l1 w2 l2,
   (i1 < i2)%nat ->
   to_pointer (nth_value i1 (list_ltuple a)) = ok p1 ->
   to_pointer (nth_value i2 (list_ltuple a)) = ok p2 ->
   nth_aarr rets i1 = Some (aarr w1 l1) ->
   nth_aarr rets i2 = Some (aarr w2 l2) ->
   memory_model.disjoint_zrange p1 (arr_size w1 l1) p2 (arr_size w2 l2)) ->
lxeutt
  (fun (r1 r2 : mem * values) =>
     exists args_bss rets_bss vs_src m2' vs_stack,
       encode_vals (seq.map eval_atype (extern_inputs rets args))
                   (extern_input_values rets vs1) = ok args_bss /\
       vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss = ok vs_src /\
       store_extern_rets rets 0 (list_ltuple a) rets_bss m2 = ok (m2', vs_stack) /\
       r1 = (m1, vs_src) /\
       r2 = (m2', vs_stack) /\
       Forall3 (extern_ret_rel m2') rets vs_src vs_stack)
  (exec_syscall_u m1 (ExternFun name args rets) vs1)
  (exec_syscall_s m2 (ExternFun name args rets) vs2).
Proof.
move=> hsup hcast hderef hstore_ok hbound hdisj.
rewrite /exec_syscall_u /exec_externfun_u /exec_syscall_s /=.
rewrite /iassert hsup /= !bind_ret_l /=.
case henc: (encode_vals (seq.map eval_atype (extern_inputs rets args))
                        (extern_input_values rets vs1)) => [bss|e] /=.
{ case hcast0: (sem_syscall_cast (ExternFun name args rets) vs2) => [a0|e0] /=.
  { have hcast2 : a = a0 by congruence.
    subst a0. rewrite /= !bind_ret_l /=.
    rewrite /sem_syscall_s_deref /exec_externfun_s_deref /=.
    rewrite (hderef bss henc) /= !bind_ret_l /=.
    rewrite /sem_syscall /exec_externfun_s_core /iassert hsup /= !bind_ret_l /=.
    rewrite !bind_bind.
    apply: (xrutt_bind (RR := eq)).
    { apply: xrutt_trigger; first exact: RPre_eq_refl.
      by move=> t1 t2 heq; apply: RPost_eqI heq. }
    move=> rets_bss r2 heq; subst r2.
    rewrite /exec_externfun_s_store /=.
    case hsrc: (vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss) => [vs_src|e1] /=.
    { rewrite bind_ret_l.
      case hstore: (store_extern_rets rets 0 (list_ltuple a) rets_bss m2) => [[m2' vs]|e2] /=.
      { case hvt: (sem_tuple_of_values (sc_out_s (ExternFun name args rets)) vs) => [t|e3] /=.
        { have hlt : list_ltuple t = vs.
            exact: exec_externfun_s_store_ltuple hstore hvt.
          rewrite bind_ret_l hlt.
          apply: xrutt_Ret.
          exists bss, rets_bss, vs_src, m2', vs.
          split.
          { by []. }
          { split; first exact hsrc.
            split; first exact hstore.
            split; first by [].
            split; first by [].
            exact: (@store_extern_rets_vals rets 0 (list_ltuple a) rets_bss m2 m2' vs vs_src hbound hdisj hsrc hstore). } }
        { have [hdef hty] := store_extern_rets_types hstore.
          have hty' : [seq type_of_val v | v <- vs] =
                      sc_out_s (ExternFun name args rets)
            by rewrite sc_out_s_extern; exact: hty.
          have [t' [hvt' _]] :=
            @sem_tuple_of_values_typed (sc_out_s (ExternFun name args rets)) vs hdef hty'.
          rewrite hvt' in hvt. discriminate hvt. } }
      { have [m2'' [vs'' hok]] := hstore_ok rets_bss vs_src hsrc.
        rewrite hok in hstore. discriminate hstore. } }
    { by rewrite bind_throw; apply: lxrutt_throw_l. } }
  { rewrite hcast in hcast0. discriminate hcast0. } }
{ by rewrite !bind_throw; apply: lxrutt_throw_l. }
Qed.


End SourceStackSyscall.
