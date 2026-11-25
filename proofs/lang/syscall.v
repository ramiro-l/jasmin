(* Syscall syntax and signatures.

   A syscall is either [RandomBytes] or an external function [ExternFun].
   The oracle events are [Rnd] (random bytes) and [Ext] (external-call
   bytes).  Both events carry bytes; the source/stack semantics are
   responsible for turning those bytes into values or memory writes.

   Current restriction: external calls may take array arguments, but may
   only return words.  The intended ABI for array results is to return a
   pointer in a register and let the caller read the array through it. *)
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

(* External signature: words and arrays for arguments and results.
   TODO: remove [all atype_noarr rets] once array results are supported *)
Definition extern_supported (args rets : seq atype) : bool :=
  all extern_type args && all extern_type rets && all atype_noarr rets.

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
