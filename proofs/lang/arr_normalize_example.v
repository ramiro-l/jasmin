(* Ejemplo concreto del prototipo de normalizacion canonica de arreglos.
 *
 * Muestra el punto central: dos arreglos que NO son iguales (distinta
 * representacion FMapAVL: uno tiene una clave basura fuera de rango), pero
 * que si son [uincl] y tienen los mismos bytes en rango, normalizan al
 * MISMO arreglo.  Por eso el evento [Ext name args] puede compararse con
 * igualdad de Leibniz una vez normalizados los argumentos.
 *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From Coq Require Import ZArith Lia.
Require Import Jasmin.warray_ Jasmin.arr_normalize Jasmin.syscall_sem.

Import Utf8 ZArith Lia.
Local Open Scope Z_scope.

Definition v42 : u8 := wrepr U8 42.
Definition v7  : u8 := wrepr U8 7.

(* a1: solo el byte 0 esta definido. *)
Definition a1 : WArray.array 1 :=
  {| WArray.arr_data := Mz.set (Mz.empty u8) 0 v42 |}.

(* a2: mismo byte 0, pero con una clave basura (1) fuera del rango [0,1). *)
Definition a2 : WArray.array 1 :=
  {| WArray.arr_data := Mz.set (Mz.set (Mz.empty u8) 1 v7) 0 v42 |}.

(* aundef: mapa vacio, el byte 0 NO esta inicializado. *)
Definition aundef : WArray.array 1 :=
  {| WArray.arr_data := Mz.empty u8 |}.

(* 1. Los bytes en rango coinciden. *)
Example a1_a2_byte0 :
  Mz.get a1.(WArray.arr_data) 0 = Mz.get a2.(WArray.arr_data) 0.
Proof. vm_compute. reflexivity. Qed.

(* 2. Pero los arreglos NO son iguales: la clave basura se ve en el mapa. *)
Example a1_neq_a2 : a1 <> a2.
Proof.
  move=> h.
  have h' : Mz.get a1.(WArray.arr_data) 1 = Mz.get a2.(WArray.arr_data) 1
    by rewrite h.
  vm_compute in h'. done.
Qed.

Section Examples.

Context {pd : PointerData}.

(* 3. Aun asi son [uincl]: todo byte definido del izquierdo esta definido
      (con el mismo valor) en el derecho. *)
Example a1_uincl_a2 : WArray.uincl a1 a2.
Proof. apply/WArray.is_uinclP. vm_compute. reflexivity. Qed.

(* 4. Y normalizan EXACTAMENTE al mismo arreglo (igualdad de Leibniz). *)
Example a1_normalize_a2 : normalize a1 = normalize a2.
Proof. vm_compute. reflexivity. Qed.

(* 5. El truncado canonico del borde del Ext los iguala. *)
Example a1_trunc_norm_a2 :
  truncate_val_norm (carr 1) (Varr a1) =
  truncate_val_norm (carr 1) (Varr a2).
Proof. vm_compute. reflexivity. Qed.

(* 6. En cambio, con un byte indefinido en rango, el truncado canonico falla
      (esto es lo que reemplaza a la hipotesis [all val_or_def_arr]). *)
Example aundef_trunc_norm :
  truncate_val_norm (carr 1) (Varr aundef) = Error ErrType.
Proof. vm_compute. reflexivity. Qed.

End Examples.
