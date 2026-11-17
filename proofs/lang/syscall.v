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
| Ext : string -> values -> ExtEvent values.

Notation with_ExtEvent E := (ExtEvent -< E).

(* -------------------------------------------------------------------- *)
(* For typing                                                           *)

(* Before stack alloc ie uprog *)

Record syscall_sig_t := {
  scs_tin  : seq atype;
  scs_tout : seq atype
}.

Definition syscall_sig_u (o : syscall_t) : syscall_sig_t := 
  match o with
  | RandomBytes ws len => {| scs_tin := [:: aarr ws len]; scs_tout := [:: aarr ws len] |}
  | ExternFun _ args rets => {| scs_tin := args; scs_tout := rets |}
  end.

(* -------------------------------------------------------------------- *)
(* After stack alloc ie sprog *)

(* Los arrays se representan como punteros después de stack allocation. *)
Definition atype_to_reg {pd : PointerData} (t : atype) :=
  if t is aarr _ _ then aword Uptr else t.

Definition syscall_sig_s {pd:PointerData} (o:syscall_t) : syscall_sig_t := 
  match o with
  | RandomBytes _ _ => {| scs_tin := [::aword Uptr; aword Uptr]; scs_tout := [::aword Uptr] |}
  | ExternFun _ args rets => {| scs_tin := map atype_to_reg args; scs_tout := map atype_to_reg rets |}
  end.

(* -------------------------------------------------------------------- *)

Definition syscall_ans (o : syscall_t) : Type :=
  match o with
  | RandomBytes _ _ => seq u8
  | ExternFun _ _ _ => values
  end.

(* -------------------------------------------------------------------- *)

(* Un atype escalar (ie sin arrays). *)
Definition atype_noarr (t : atype) : bool :=
  match t with
  | aarr _ _ => false
  | _        => true
  end.

Lemma atype_to_reg_noarr {pd : PointerData} t : atype_noarr t -> atype_to_reg t = t.
Proof. by case: t. Qed.

Lemma eval_atype_noarr t : atype_noarr t -> is_not_carr (eval_atype t).
Proof. by case: t. Qed.

Lemma map_atype_to_reg_noarr {pd : PointerData} ts :
  all atype_noarr ts -> map (atype_to_reg (pd := pd)) ts = ts.
Proof.
elim: ts => //= t ts ih /andP [ht hts].
by rewrite (@atype_to_reg_noarr pd) // ih.
Qed.

(* Firma escalar para las funciones externas.  Mientras no modelemos la
   materializacion de arrays en memoria (stack-alloc) ni el writeback de un
   array fresco, las llamadas externas quedan restringidas a firmas sin
   arrays: en ambos niveles la semantica la rechaza con [ErrType]. *)
Definition extern_scalar (args rets : seq atype) : bool :=
  all atype_noarr args && all atype_noarr rets.
