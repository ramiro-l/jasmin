(* Prototipo: normalizacion canonica de arrays.
 *
 * Idea: `normalize` reconstruye el mapa a partir de los bytes definidos en
 * [0,s), plegando en orden canonico (ziota 0 s).  Dos arrays con los mismos
 * bytes en rango normalizan al MISMO arbol FMapAVL (igualdad de Leibniz),
 * sin necesitar extensionalidad de mapas.
 *
 * Esto es lo que hace falta para cerrar el `have ->` de
 * syscall_sem.v:152 (`truncate_vals ... vargs' = ok a`), normalizando los
 * argumentos en el borde del evento `Ext`.
 *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq ssralg.
From mathcomp Require Import word_ssrZ.
From Coq Require Import ZArith Lia.
Require Import Jasmin.warray_.

Import Utf8 ZArith Lia.

Local Open Scope Z_scope.

(* El archivo esta escrito con argumentos explicitos; el build del proyecto
   activa [Set Implicit Arguments], que volveria implicitos s/i y romperia
   las llamadas. *)
Unset Implicit Arguments.

Section NORMALIZE.

Context {pd : PointerData}.

(* Paso del fold: lee el byte i del array original y, si esta definido, lo
   escribe en el mapa acumulado.  La lectura es siempre sobre el array
   original (no sobre el acumulado), asi que el resultado solo depende de la
   secuencia de bytes leidos. *)
Definition norm_step (k : Z -> option u8) (m : Mz.t u8) (i : Z) : Mz.t u8 :=
  match k i with
  | Some w => Mz.set m i w
  | None => m
  end.

(* [foldl] en mathcomp solo existe para leyes de monoide; definimos el
   plegado generico que necesitamos. *)
Fixpoint norm_fold (k : Z -> option u8) (m : Mz.t u8) (l : list Z) : Mz.t u8 :=
  match l with
  | nil => m
  | cons i l' => norm_fold k (norm_step k m i) l'
  end.

Definition normalize {s : Z} (a : WArray.array s) : WArray.array s :=
  {| WArray.arr_data :=
       norm_fold (Mz.get a.(WArray.arr_data)) (Mz.empty u8) (ziota 0 s) |}.

(* El fold solo depende de los valores leidos en las posiciones de la lista:
   si k1 y k2 coinciden en l, los dos folds son identicos. *)
Lemma fold_norm_congr (l : list Z) (k1 k2 : Z -> option u8) (m : Mz.t u8) :
  (forall i, i \in l -> k1 i = k2 i) ->
  norm_fold k1 m l = norm_fold k2 m l.
Proof.
  move=> h; move: h.
  elim: l m => [|i l ih] m h /=.
  - by [].
  - have hi : k1 i = k2 i by apply: h; rewrite in_cons eq_refl.
    rewrite /norm_step hi.
    by apply: ih => j hj; apply: h; rewrite in_cons hj orbT.
Qed.

Lemma normalize_congr s (a1 a2 : WArray.array s) :
  (forall i, i \in ziota 0 s ->
     Mz.get a1.(WArray.arr_data) i = Mz.get a2.(WArray.arr_data) i) ->
  normalize a1 = normalize a2.
Proof.
  move=> h; rewrite /normalize /=.
  have heq :
    norm_fold (Mz.get a1.(WArray.arr_data)) (Mz.empty u8) (ziota 0 s) =
    norm_fold (Mz.get a2.(WArray.arr_data)) (Mz.empty u8) (ziota 0 s).
  { by apply: fold_norm_congr. }
  by rewrite heq.
Qed.

(* -------------------------------------------------------------------------- *)
(* Puente con [uincl] / [is_init].                                            *)
(* -------------------------------------------------------------------------- *)

(* [uincl] es dirigido: todo byte definido del izquierdo esta definido (con el
   mismo valor) en el derecho.  Lo pasamos a [get8] (el campo coreMem). *)
Lemma uincl_get8 {s} (a1 a2 : WArray.array s) i w :
  WArray.uincl a1 a2 ->
  WArray.get8 a1 i = ok w ->
  WArray.get8 a2 i = ok w.
Proof.
  move=> [_ hu] hg.
  have hr1 : read a1 Aligned i U8 = ok w by rewrite -get_read8.
  have hr2 : read a2 Aligned i U8 = ok w by apply: hu hr1.
  by rewrite -get_read8 in hr2.
Qed.

(* Si [get8] devuelve [ok w], el mapa subyacente tiene [Some w] en i. *)
Lemma get8_get {s} (a : WArray.array s) i w :
  WArray.get8 a i = ok w ->
  Mz.get a.(WArray.arr_data) i = Some w.
Proof.
  rewrite /WArray.get8.
  t_xrbindP => hb hi.
  rewrite /WArray.is_init in hi.
  case hg : (Mz.get a.(WArray.arr_data) i) => [w0|].
  - move=> hw; simpl in hw; by rewrite hw.
  - by rewrite hg in hi.
Qed.

Lemma in_ziota_bounds s i : i \in ziota 0 s -> 0 <= i < s.
Proof.
  rewrite in_ziota => /andP [hx hy].
  eapply Z.leb_le in hx. eapply Z.ltb_lt in hy. lia.
Qed.

(* Clave: con [uincl] y el izquierdo inicializado en rango, los mapas
   subyacentes coinciden en todas las posiciones de [ziota 0 s]. *)
Lemma get_eq_of_uincl s (a1 a2 : WArray.array s) :
  WArray.uincl a1 a2 ->
  (forall i, i \in ziota 0 s -> WArray.is_init a1 i) ->
  forall i, i \in ziota 0 s ->
    Mz.get a1.(WArray.arr_data) i = Mz.get a2.(WArray.arr_data) i.
Proof.
  move=> hu hinit i hi.
  have [hlo hhi] := in_ziota_bounds s i hi.
  have hb : WArray.in_bound a1 i by apply/WArray.in_boundP; lia.
  move: (hinit i hi); rewrite /WArray.is_init.
  case hget : (Mz.get a1.(WArray.arr_data) i) => [w|] //.
  move=> _.
  have hg1 : WArray.get8 a1 i = ok w.
  { by rewrite /WArray.get8 /assert hb /WArray.is_init hget /=. }
  have hg2 : WArray.get8 a2 i = ok w by apply: uincl_get8 hu hg1.
  by rewrite (get8_get a2 i w hg2).
Qed.

(* Version final: dos arrays con los mismos bytes definidos en rango
   normalizan exactamente al mismo array (igualdad de Leibniz). *)
Lemma normalize_eq_of_uincl s (a1 a2 : WArray.array s) :
  WArray.uincl a1 a2 ->
  all (WArray.is_init a1) (ziota 0 s) ->
  normalize a1 = normalize a2.
Proof.
  move=> hu hdef.
  apply: normalize_congr => i hi.
  have h := get_eq_of_uincl s a1 a2 hu (fun j hj => allP hdef j hj) i hi.
  exact h.
Qed.

End NORMALIZE.
