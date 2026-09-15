(* * Jasmin semantics with “partial values”. *)

(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool seq ssralg.
From Coq Require Import ZArith.
Require Export utils syscall wsize word type low_memory sem_type values.
Import Utf8.

Local Open Scope Z_scope.




Section SourceSysCall.

Context
  {pd: PointerData}
  {syscall_state : Type}
  {sc_sem : syscall_sem syscall_state} .

Definition exec_getrandom_u (scs : syscall_state) len vs :=
  Let _ :=
    match vs with
    | [:: v] => to_arr len v
    | _ => type_error
    end in
  let sd := get_random scs len in
  Let t := WArray.fill len sd.2 in
  ok (sd.1, [::Varr t]).

Definition exec_syscall_u
  {pd : PointerData}
  (scs : syscall_state_t)
  (m : mem)
  (o : syscall_t)
  (vs : values) :
  exec (syscall_state_t * mem * values) :=
  match o with
  | RandomBytes ws n =>
      let len := arr_size ws n in
      Let sv := exec_getrandom_u scs len vs in
      ok (sv.1, m, sv.2)
  | ExternFun _ _ _ => type_error
  end.

Lemma exec_syscallPu scs m o vargs vargs' rscs rm vres :
  exec_syscall_u scs m o vargs = ok (rscs, rm, vres) →
  values_uincl vargs vargs' →
  exists2 vres' : values,
    exec_syscall_u scs m o vargs' = ok (rscs, rm, vres') & values_uincl vres vres'.
Proof.
  rewrite /exec_syscall_u; case: o => [ ws p | s tin tout ].
  - t_xrbindP => -[scs' v'] /= h ??? hu; subst scs' m v'.
    move: h; rewrite /exec_getrandom_u.
    case: hu => // va va' ?? /of_value_uincl_te h [] //.
    t_xrbindP => a /h{h}[? /= -> ?] ra hra ??; subst rscs vres.
    by rewrite hra /=; eexists; eauto.
  - discriminate.
Qed.

Definition mem_equiv m1 m2 := stack_stable m1 m2 /\ validw m1 =3 validw m2.

Lemma exec_syscallSu scs m o vargs rscs rm vres :
  exec_syscall_u scs m o vargs = ok (rscs, rm, vres) →
  mem_equiv m rm.
Proof.
  rewrite /exec_syscall_u; case: o => [ ws p | s tin tout ].
  - by t_xrbindP => -[scs' v'] /= _ _ <- _.
  - discriminate.
Qed.

(* -------------------------------------------------------------------- *)
(* Conversion de una lista de valores (runtime) a una tupla tipada
   [sem_tuple ts].  Se usa para darle forma a lo que devuelve el oraculo
   [extern_call]: los tipos los fija la ABI ([syscall_sig_s]), no el
   oraculo, asi que esta conversion es la que valida el resultado.
   Si la cantidad de valores no coincide con la de tipos, o algun valor
   no tiene el tipo esperado, la conversion falla con [ErrType]. *)
Fixpoint vals_to_tuple (ts : seq ctype) (vs : values) : exec (sem_tuple ts) :=
  match ts as ts' return values -> exec (sem_tuple ts') with
  | [::] => fun vs => if vs is [::] then ok tt else type_error
  | t :: ts' => fun vs =>
      if vs is v :: vs'
      then Let x := of_val t v in
      Let xs := vals_to_tuple ts' vs' in
      (* [of_val] da un [sem_t t]; la tupla pide [sem_ot t], y [sem_prod_id]
         es exactamente el pasaje (mete un [Some] solo para [cbool]). *)
      ok (add_tuple (sem_prod_id x) xs)
      else type_error
  end vs.

(* PENDIENTE: lemma de afinamiento para [vals_to_tuple]
   (si [values_uincl vs vs'] y la conversion de [vs] da [v], entonces la de
   [vs'] da un [v'] afinado).  No es necesaria todavia para la semantica,
   pero hara falta cuando [extern_call] tenga que respetar [values_uincl];
   [val_uincl] sobre tuplas no se descompone directo con [add_tuple], asi
   que hay que pasar por [list_ltuple] (values.v:722). *)

(* -------------------------------------------------------------------- *)
(* Recolecta los argumentos currificados de un [sem_prod] en una lista de
   [values], para poder pasarselos enteros a [extern_call].
   Cada argumento se convierte a [value] con [to_val] (values.v).
   Es el analogo heterogeneo de [curry] (sem_type.v). *)
Fixpoint collect_args (ts : seq ctype) {A : Type} :
  (values -> A) -> sem_prod ts A :=
  match ts as ts' return ((values -> A) -> sem_prod ts' A) with
  | [::] => fun f => f [::]
  | t :: ts' => fun f v => collect_args ts' (fun vs => f (to_val v :: vs))
  end.

End SourceSysCall.

Section Section.

Context {pd: PointerData} {syscall_state : Type} {sc_sem : syscall_sem syscall_state}.

Definition exec_getrandom_s_core (scs : syscall_state_t) (m : mem) (p:pointer) (len:pointer) : exec (syscall_state_t * mem * pointer) :=
  let len := wunsigned len in
  let sd := syscall.get_random scs len in
  Let m := fill_mem m p sd.2 in
  ok (sd.1, m, p).

Lemma exec_getrandom_s_core_stable scs m p len rscs rm rp :
  exec_getrandom_s_core scs m p len = ok (rscs, rm, rp) →
  stack_stable m rm.
Proof. by rewrite /exec_getrandom_s_core; t_xrbindP => rm' /fill_mem_stack_stable hf ? <- ?. Qed.

Lemma exec_getrandom_s_core_validw scs m p len rscs rm rp :
  exec_getrandom_s_core scs m p len = ok (rscs, rm, rp) →
  validw m =3 validw rm.
Proof. by rewrite /exec_getrandom_s_core; t_xrbindP => rm' /fill_mem_validw_eq hf ? <- ?. Qed.

Definition sem_syscall (o:syscall_t) :
     syscall_state_t -> mem -> sem_prod (map eval_atype (syscall_sig_s o).(scs_tin)) (exec (syscall_state_t * mem * sem_tuple (map eval_atype (syscall_sig_s o).(scs_tout)))) :=
  match o as o' return
    syscall_state_t -> mem -> sem_prod (map eval_atype (syscall_sig_s o').(scs_tin)) (exec (syscall_state_t * mem * sem_tuple (map eval_atype (syscall_sig_s o').(scs_tout))))
  with
  | RandomBytes _ _ => exec_getrandom_s_core
  | ExternFun name args rets =>
      fun scs m => collect_args (map eval_atype (map atype_to_reg args))
        (fun vargs =>
           let sd := extern_call scs name vargs in
           Let t := vals_to_tuple (map eval_atype (map atype_to_reg rets)) sd.2 in
           ok (sd.1, m, t))
  end.

Definition exec_syscall_s (scs : syscall_state_t) (m : mem) (o:syscall_t) vs : exec (syscall_state_t * mem * values) :=
  let semi := sem_syscall o in
  Let: (scs', m', t) := app_sopn _ (semi scs m) vs in
  ok (scs', m', list_ltuple t).

(* Todo argumento de un syscall, despues de la traduccion de la ABI, es un
   escalar (un registro): nunca un array. *)
Lemma atype_to_reg_noarr t : is_not_carr (eval_atype (atype_to_reg t)).
Proof. by case: t => //= ws n. Qed.
Lemma syscall_sig_s_noarr o : all is_not_carr (map eval_atype (syscall_sig_s o).(scs_tin)).
Proof.
  case: o => [ _ _ | s tin tout ] //=.
  elim: tin => [|t tin IH] //=.
  by rewrite atype_to_reg_noarr IH.
Qed.

Lemma exec_syscallPs_eq scs m o vargs vargs' rscs rm vres :
  exec_syscall_s scs m o vargs = ok (rscs, rm, vres) →
  values_uincl vargs vargs' →
  exec_syscall_s scs m o vargs' = ok (rscs, rm, vres).
Proof.
  rewrite /exec_syscall_s; t_xrbindP => -[[scs' m'] t] happ [<- <- <-] hu.
  by have -> := vuincl_sopn (syscall_sig_s_noarr o) hu happ.
Qed.

Lemma exec_syscallPs scs m o vargs vargs' rscs rm vres :
  exec_syscall_s scs m o vargs = ok (rscs, rm, vres) →
  values_uincl vargs vargs' →
  exists2 vres' : values,
    exec_syscall_s scs m o vargs' = ok (rscs, rm, vres') & values_uincl vres vres'.
Proof.
  move=> h1 h2; rewrite (exec_syscallPs_eq h1 h2).
  by exists vres=> //; apply List_Forall2_refl.
Qed.

Lemma sem_syscall_equiv o scs m :
  mk_forall (fun (rm: (syscall_state_t * mem * _)) => mem_equiv m rm.1.2)
            (sem_syscall o scs m).
Proof.
  case: o => [ _ws _len | s tin tout ] /=.
  - move=> p len [[scs' rm] t] /= hex; split.
    + by apply: exec_getrandom_s_core_stable hex.
    by apply: exec_getrandom_s_core_validw hex.
  (* ExternFun: el oraculo no toca la memoria, asi que m' es m.
     FIXME (admit temporal): la prueba estructural no cierra porque
     [collect_args] captura cada argumento DENTRO del closure, y como los
     argumentos tienen tipos distintos (uno por ctype), el cuerpo del [IH]
     queda con [vargs] mientras la meta tiene [to_val v :: vs]: la induccion
     no unifica.  Arreglo previsto (ver notas): hacer que el oraculo reciba
     la lista [values] directamente desde [exec_syscall_s], donde ya existe,
     en vez de reconstruirla con [collect_args]. *)
  - admit.
Admitted.

Lemma exec_syscallSs scs m o vargs rscs rm vres :
  exec_syscall_s scs m o vargs = ok (rscs, rm, vres) →
  mem_equiv m rm.
Proof.
  rewrite /exec_syscall_s; t_xrbindP => -[[scs' m'] t] happ [_ <- _].
  apply (mk_forallP (sem_syscall_equiv o scs m) happ).
Qed.

End Section.
