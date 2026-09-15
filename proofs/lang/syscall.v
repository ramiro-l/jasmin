From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool seq eqtype ssralg.
From Coq Require Import PArith ZArith.
Require Import strings.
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

(* After stack alloc ie sprog *)

(* Traduccion de un atype a aquello que realmente viaja en un registro.
   Post stack-alloc un array ya es un puntero a su zona de stack, asi que
   se materializa en un registro como un puntero (aword Uptr).
   El resto de los tipos escalares viajan tal cual. *)
Definition atype_to_reg {pd:PointerData} (t : atype) : atype :=
  match t with
  | aarr _ _ => aword Uptr
  | t        => t
  end.

Definition syscall_sig_s {pd:PointerData} (o:syscall_t) : syscall_sig_t := 
  match o with
  | RandomBytes _ _ => {| scs_tin := [::aword Uptr; aword Uptr]; scs_tout := [::aword Uptr] |}
  | ExternFun _ args rets =>
      {| scs_tin := map atype_to_reg args;
         scs_tout := map atype_to_reg rets |}
  end.


(* -------------------------------------------------------------------- *)
(* For the semantic                                                     *)
Class syscall_sem (syscall_state : Type) := {
  get_random : syscall_state -> Z -> syscall_state * seq u8;
  (* Oráculo de las llamadas a funciones externas.
     Modela la función externa como una función pura: recibe el nombre
     (para poder distinguir unas de otras), los valores ya materializados
     y el estado, y devuelve valores nuevos. No toca memoria.
     Los TIPOS de esos valores no los elige el oráculo: vienen dados por
     [syscall_sig_s], y [sem_syscall] verifica que la lista devuelta tenga
     la forma esperada. *)
  extern_call : syscall_state -> string -> values -> syscall_state * values
}.


Definition syscall_state_t {syscall_state : Type} {sc_sem: syscall_sem syscall_state} := syscall_state.
