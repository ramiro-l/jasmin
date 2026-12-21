(* Sintaxis, eventos y firmas de las syscalls.

   Una syscall es [RandomBytes] o una función externa [ExternFun].  Los eventos
   del oráculo son [Rnd] (bytes aleatorios) y [Ext] (bytes de una llamada
   externa).  Ambos eventos transportan bytes: las semánticas fuente y stack
   son las responsables de convertirlos en valores o escrituras en memoria.

   Las funciones externas reciben y devuelven palabras y arreglos.  Los
   arreglos siguen la convención posicional: los primeros [extern_num_outs]
   argumentos (los resultados arreglo) son también destinos de salida, y el
   resultado k se escribe a través del argumento k.

   Este archivo contiene solo definiciones; los lemas están en [syscall_sem]. *)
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

(* -------------------------------------------------------------------------- *)
(* Sintaxis y eventos                                                         *)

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
(* Tipado                                                                     *)

Record syscall_sig_t := {
  scs_tin  : seq atype;
  scs_tout : seq atype
}.

(* Respuesta cruda del oráculo para cada syscall. *)
Definition syscall_ans (o : syscall_t) : Type :=
  match o with
  | RandomBytes _ _ => seq u8
  | ExternFun _ _ _ => seq (seq u8)
  end.

(* -------------------------------------------------------------------------- *)
(* Auxiliares                                                                 *)

(* [atype_noarr t] vale si [t] no es un arreglo. *)
Definition atype_noarr (t : atype) : bool :=
  if t is aarr _ _ then false else true.

(* Vista stack de un atype: los arreglos pasan a ser punteros. *)
Definition atype_to_reg {pd : PointerData} (t : atype) :=
  if atype_noarr t then t else aword Uptr.

(* -------------------------------------------------------------------------- *)
(* Firmas de funciones externas                                               *)

(* Las externas solo hablan de palabras y arreglos. *)
Definition extern_type (t : atype) : bool :=
  is_aarr t || is_aword t.

(* Firma externa soportada: palabras y arreglos en argumentos y resultados. *)
Definition extern_supported_all (args rets : seq atype) : bool :=
  all extern_type args && all extern_type rets.

(* Convención posicional (la misma que en las llamadas exportadas).

   Los resultados arreglo de una externa no son valores nuevos: se escriben
   sobre los primeros argumentos.  Si [rets] tiene n resultados arreglo, los
   primeros n argumentos son las salidas, y el k-ésimo resultado arreglo se
   escribe a través del argumento k.

   Ejemplo:
     args = [:: aarr U8 4; aarr U8 8; aword U32]
     rets = [:: aarr U8 4; aword U32; aarr U8 8]
   - [extern_num_outs rets] = 2: los argumentos 0 y 1 son salidas;
   - el resultado 0 va al argumento 0 y el resultado 2 al argumento 1
     ([extern_rets_cc 0 rets] = [:: Some 0; None; Some 1]);
   - al oráculo se le envían los tres argumentos, salidas incluidas.

   Esto último es deliberado: una externa recibe un puntero por cada arreglo
   y nada le impide leerlo, sea o no una salida.  Excluir las salidas sería
   afirmar que el callee no las lee, una condición que no se puede hacer
   cumplir; sobre-aproximar lo que lee es sano, sub-aproximarlo desacopla la
   semántica de lo que ocurre en la ejecución real.  Como contrapartida,
   pasar un arreglo sin inicializar a una externa es comportamiento
   indefinido: [encode_vals] falla sobre él. *)

(* Cantidad de salidas: un argumento por cada resultado arreglo. *)
Definition extern_num_outs (rets : seq atype) : nat :=
  count is_aarr rets.

(* El argumento [i] es una salida. *)
Definition extern_is_output (rets : seq atype) (i : nat) : bool :=
  Nat.ltb i (extern_num_outs rets).

(* Para cada resultado, el argumento por el que se escribe ([None] si no es
   arreglo).  [k] es el índice del próximo argumento de salida. *)
Fixpoint extern_rets_cc (k : nat) (rets : seq atype) : seq (option nat) :=
  match rets with
  | [::] => [::]
  | t :: ts =>
      if is_aarr t then Some k :: extern_rets_cc (S k) ts
      else None :: extern_rets_cc k ts
  end.

(* -------------------------------------------------------------------------- *)
(* Antes de stack alloc, es decir uprog                                       *)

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
(* Después de stack alloc, es decir sprog                                     *)

Definition syscall_sig_s {pd : PointerData} (o : syscall_t) : syscall_sig_t :=
  match o with
  | RandomBytes _ _ =>
      {| scs_tin  := [:: aword Uptr; aword Uptr];
         scs_tout := [:: aword Uptr] |}
  | ExternFun _ args rets =>
      {| scs_tin  := map atype_to_reg args;
         scs_tout := map atype_to_reg rets |}
  end.
