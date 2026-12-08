(* Syscall syntax and signatures.

   A syscall is either [RandomBytes] or an external function [ExternFun].
   The oracle events are [Rnd] (random bytes) and [Ext] (external-call
   bytes).  Both events carry bytes; the source/stack semantics are
   responsible for turning those bytes into values or memory writes.

   External calls may take and return words and arrays.  Arrays are passed
   positionally: the first [extern_num_outs] arguments (the array results)
   are also output destinations, and result k is written back through
   argument k. *)
From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool seq eqtype ssralg.
From Coq Require Import PArith ZArith.
Require Import strings.
From ITree Require Import ITree.
Require Import
  word
  type
  values
  utils.

#[only(eqbOK)] derive
Variant syscall_t : Type := 
  | RandomBytes of wsize & Z
  | ExternFun of string & seq atype & seq atype.

HB.instance Definition _ := hasDecEq.Build syscall_t syscall_t_eqb_OK.

Variant RndEvent : Type -> Type :=
| Rnd : Z -> RndEvent (seq u8).

Notation with_RndEvent E := (RndEvent -< E).

Variant ExtEvent : Type -> Type :=
| Ext : string -> seq (seq u8) -> ExtEvent (seq (seq u8)).

Notation with_ExtEvent E := (ExtEvent -< E).

(* -------------------------------------------------------------------------- *)
(* For typing                                                                 *)

Record syscall_sig_t := {
  scs_tin  : seq atype;
  scs_tout : seq atype
}.

Definition syscall_ans (o : syscall_t) : Type :=
  match o with
  | RandomBytes _ _ => seq u8
  | ExternFun _ _ _ => seq (seq u8)
  end.

(* -------------------------------------------------------------------------- *)
(* Utilities:                                                                 *)

(* [atype_noarr t] is true when [t] is not an array. *)
Definition atype_noarr (t : atype) : bool :=
  if t is aarr _ _ then false else true.

(* Stack view of an atype: arrays become their pointer representation. *)
Definition atype_to_reg {pd : PointerData} (t : atype) :=
  if atype_noarr t then t else aword Uptr.

(* -------------------------------------------------------------------------- *)
(* External-call signatures                                                   *)

(* Externals only speak about words and arrays. *)
Definition extern_type (t : atype) : bool :=
  is_aarr t || is_aword t.

(* General external signature: words and arrays for arguments and results. *)
Definition extern_supported_all (args rets : seq atype) : bool :=
  all extern_type args && all extern_type rets.

(* Positional convention (same as exported calls): the first arguments are
   also the outputs.  The number of outputs is the number of array results. *)
Definition extern_num_outs (rets : seq atype) : nat :=
  count is_aarr rets.

Definition extern_is_output (rets : seq atype) (i : nat) : bool :=
  Nat.ltb i (extern_num_outs rets).

(* The k-th array result aliases argument k. *)
Fixpoint extern_rets_cc (k : nat) (rets : seq atype) : seq (option nat) :=
  match rets with
  | [::] => [::]
  | t :: ts =>
      if is_aarr t then Some k :: extern_rets_cc (S k) ts
      else None :: extern_rets_cc k ts
  end.

(* Arguments actually sent to the oracle: the first [extern_num_outs] are
   output destinations and must be excluded (their initial contents may be
   uninitialized). *)
Fixpoint extern_inputs_aux (rets : seq atype) (i : nat) (args : seq atype)
  : seq atype :=
  match args with
  | [::] => [::]
  | t :: ts =>
      if extern_is_output rets i then extern_inputs_aux rets (S i) ts
      else t :: extern_inputs_aux rets (S i) ts
  end.

Definition extern_inputs rets args := extern_inputs_aux rets 0 args.

Fixpoint extern_input_values_aux (rets : seq atype) (i : nat) (vs : values)
  : values :=
  match vs with
  | [::] => [::]
  | v :: vs' =>
      if extern_is_output rets i then extern_input_values_aux rets (S i) vs'
      else v :: extern_input_values_aux rets (S i) vs'
  end.

Definition extern_input_values rets vs := extern_input_values_aux rets 0 vs.

Lemma extern_input_values_aux_uincl rets i vs vs' :
  values_uincl vs vs' ->
  values_uincl (extern_input_values_aux rets i vs)
               (extern_input_values_aux rets i vs').
Proof.
  move: vs' i. elim: vs => [|v vs ih] vs' i.
  - case: vs' => [|v' vs'].
    + by move=> /List_Forall2_inv.
    + by move=> /List_Forall2_inv.
  - case: vs' => [|v' vs'].
    + by move=> /List_Forall2_inv.
    + move=> /List_Forall2_inv [hv hvs].
      rewrite /=.
      case: (extern_is_output rets i) => /=.
      * by apply: ih.
      * apply: List.Forall2_cons.
        + exact: hv.
        + exact: (ih vs' (S i) hvs).
Qed.

Lemma extern_input_values_uincl rets vs vs' :
  values_uincl vs vs' ->
  values_uincl (extern_input_values rets vs)
               (extern_input_values rets vs').
Proof. exact: extern_input_values_aux_uincl. Qed.

(* -------------------------------------------------------------------------- *)
(* Before stack alloc ie uprog                                                *)

Definition syscall_sig_u (o : syscall_t) : syscall_sig_t :=
  match o with
  | RandomBytes ws len =>
      {| scs_tin  := [:: aarr ws len];
         scs_tout := [:: aarr ws len] |}
  | ExternFun _ args rets =>
      {| scs_tin  := args;
         scs_tout := rets |}
  end.

(* -------------------------------------------------------------------------- *)
(* After stack alloc ie sprog                                                 *)

Definition syscall_sig_s {pd : PointerData} (o : syscall_t) : syscall_sig_t :=
  match o with
  | RandomBytes _ _ =>
      {| scs_tin  := [:: aword Uptr; aword Uptr];
         scs_tout := [:: aword Uptr] |}
  | ExternFun _ args rets =>
      {| scs_tin  := map atype_to_reg args;
         scs_tout := map atype_to_reg rets |}
  end.
