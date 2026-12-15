From Stdlib Require Import ZArith Lia.
From HB Require Import structures.

From mathcomp Require Import
  ssreflect
  ssralg
  ssrfun
  ssrbool
  ssrnat
  eqtype
  fintype
  matrix
  order
  seq
  word
  word_ssrZ
.

Require Import
  utils
  word
  warray_
  memory_model
  low_memory
  type
  values
.

Import Order.TTheory.

#[local] Open Scope ring_scope.
#[local] Open Scope Z.

(**)

Require Import ZArith.
Import Znat.
Import Z2Nat.
Require Import Stdlib.Program.Equality.

Section WSEQ.

Definition wseq : Type := seq u8.

Definition dummy_wseq : wseq := [::].

Definition wseq_of_arr (len : Z) (a : WArray.array len) : wseq :=
  rdflt [::] (mapM (WArray.get8 a) (ziota 0 len)).

(* -------------------------------------------------------------------- *)
(* Serialización entre [value]s y secuencias de bytes.                   *)
(* -------------------------------------------------------------------- *)

(* Versión total, usada para comparar valores (ignora errores). *)
Definition wseq_of_val (t : ctype) (v : value) : wseq :=
  let v' :=
    match t with
    | carr p => Let a := to_arr p v in ok (wseq_of_arr a)
    | cword ws => Let w := to_word ws v in ok (split_vec 8 w)
    | _ => ok [::]
    end
  in
  rdflt [::] v'.

Definition cast_vals (tys : seq ctype) (vs : values) : seq wseq :=
  [seq wseq_of_val x.1 x.2 | x <- zip tys vs].

(* Versión que propaga errores: valida tipo, largo y definición. *)
Definition encode_val (t : ctype) (v : value) : exec wseq :=
  match t with
  | cword ws => Let w := to_word ws v in ok (LE.encode w)
  | carr n   => Let a := to_arr n v in
               mapM (WArray.get Aligned AAscale U8 a) (ziota 0 n)
  | _        => type_error
  end.

Fixpoint encode_vals (tys : seq ctype) (vs : values) : exec (seq wseq) :=
  match tys, vs with
  | [::], [::] => ok [::]
  | t :: ts, v :: vs' =>
      Let bs  := encode_val t v in
      Let bss := encode_vals ts vs' in
      ok (bs :: bss)
  | _, _ => type_error
  end.

Lemma encode_val_truncate_word ws v v' v2 :
  truncate_val (cword ws) v = ok v2 ->
  truncate_val (cword ws) v' = ok v2 ->
  encode_val (cword ws) v = encode_val (cword ws) v'.
Proof.
  move=> h1 h2.
  move: h1 => /truncate_val_typeE [w0 [ws' [w' [htr [hv hvt]]]]].
  subst v.
  rewrite hvt in h2.
  have h2' : to_word ws v' = ok w0.
  + move: h2 => /truncate_val_typeE [w1 [ws2 [w2 [htr2 [hv2 hvt2]]]]].
    injection hvt2 as <-.
    subst v'.
    by rewrite /to_word htr2.
  by rewrite /encode_val /= htr h2'.
Qed.

Lemma encode_val_truncate_val ws v bs :
  encode_val (cword ws) v = ok bs ->
  exists v2, truncate_val (cword ws) v = ok v2.
Proof.
  move=> h; move: h; rewrite /encode_val; t_xrbindP=> w hw hbs.
  exists (Vword w).
  by rewrite /truncate_val /of_val hw /=.
Qed.

Definition val_of_wseq (t : ctype) (bs : wseq) : exec value :=
  match t with
  | cword ws =>
      Let _ := assert (size bs == Z.to_nat (wsize_size ws)) ErrType in
      ok (Vword (LE.decode ws bs))
  | carr n   => Let a := WArray.fill n bs in ok (Varr a)
  | _        => type_error
  end.

Fixpoint vals_of_wseqs (tys : seq ctype) (bss : seq wseq) : exec values :=
  match tys, bss with
  | [::], [::] => ok [::]
  | t :: ts, bs :: bss' =>
      Let v  := val_of_wseq t bs in
      Let vs := vals_of_wseqs ts bss' in
      ok (v :: vs)
  | _, _ => type_error
  end.

Lemma val_of_wseq_type t bs v :
  val_of_wseq t bs = ok v -> type_of_val v = t.
Proof.
  case: t => [| | n | ws] //=.
  - t_xrbindP=> a _ <-. done.
  by t_xrbindP=> _ <-.
Qed.

Lemma vals_of_wseqs_types tys bss vs :
  vals_of_wseqs tys bss = ok vs -> map type_of_val vs = tys.
Proof.
  move: bss vs. elim: tys => [|t ts ih]; move=> bss vs.
  - case: bss => [|bs bss].
    + by move=> [<-].
    + by move=> H; done.
  - case: bss => [|bs bss].
    + by move=> H; done.
    + rewrite /=.
      t_xrbindP=> v hv vs0 hvs <-.
      rewrite /= (val_of_wseq_type hv).
      by rewrite (ih _ _ hvs).
Qed.

Lemma val_of_wseq_truncate t bs v :
  val_of_wseq t bs = ok v -> truncate_val t v = ok v.
Proof.
  case: t => [| | n | ws] //=.
  - t_xrbindP=> a ha <-.
    by rewrite /truncate_val /= /of_val /= WArray.castK.
  by t_xrbindP=> _ <-; rewrite /truncate_val /= /of_val /= truncate_word_u.
Qed.

Lemma truncate_vals_cons t ts v vs :
  truncate_val t v = ok v ->
  truncate_vals ts vs = ok vs ->
  truncate_vals (t :: ts) (v :: vs) = ok (v :: vs).
Proof.
  move=> h1 h2.
  by rewrite /truncate_vals in h2 *; rewrite /= h1 h2.
Qed.

Lemma vals_of_wseqs_truncate tys bss vs :
  vals_of_wseqs tys bss = ok vs -> truncate_vals tys vs = ok vs.
Proof.
  move: bss vs. elim: tys => [|t ts ih]; move=> bss vs.
  - case: bss => [|bs bss].
    + by move=> [<-].
    + by move=> H; done.
  - case: bss => [|bs bss].
    + by move=> H; done.
    + rewrite /=.
      t_xrbindP=> v hv vs0 hvs <-.
      by apply: truncate_vals_cons;
         [exact: val_of_wseq_truncate hv | exact: ih _ _ hvs].
Qed.

(* Descomposición de [vals_of_wseqs] con una palabra a la cabeza. *)
Lemma vals_of_wseqs_word ws ts bs bss' v vs_src :
  val_of_wseq (cword ws) bs = ok v ->
  vals_of_wseqs (cword ws :: ts) (bs :: bss') = ok vs_src ->
  exists vs_tail, vals_of_wseqs ts bss' = ok vs_tail /\ vs_src = v :: vs_tail.
Proof.
  move=> hv hsrc.
  move: hsrc; rewrite /vals_of_wseqs hv /=.
  t_xrbindP=> vs_tail htl hfinal.
  exists vs_tail; split; [exact: htl | by inversion hfinal].
Qed.


(* Descomposición de [vals_of_wseqs] con un arreglo a la cabeza. *)
Lemma vals_of_wseqs_arr ws len ts bs bss' a vs_src :
  WArray.fill (arr_size ws len) bs = ok a ->
  vals_of_wseqs (carr (arr_size ws len) :: ts) (bs :: bss') = ok vs_src ->
  exists vs_tail, vals_of_wseqs ts bss' = ok vs_tail /\ vs_src = Varr a :: vs_tail.
Proof.
  move=> hwf hsrc.
  move: hsrc; rewrite /vals_of_wseqs /val_of_wseq hwf /=.
  t_xrbindP=> vs_tail htl hfinal.
  exists vs_tail; split; [exact: htl | by inversion hfinal].
Qed.


(* Si una palabra no se decodifica, falla toda la lista. *)
Lemma vals_of_wseqs_aword_error (ws : wsize) ts bs bss e :
val_of_wseq (eval_atype (aword ws)) bs = Error e ->
vals_of_wseqs [seq eval_atype t | t <- aword ws :: ts] (bs :: bss) = Error e.
Proof.
move=> h.
rewrite /vals_of_wseqs.
cbn [map].
by rewrite h.
Qed.


Lemma mapM_get_uincl {len1 len2} (a1 : WArray.array len1)
  (a2 : WArray.array len2) l :
  WArray.uincl a1 a2 ->
  forall bs, mapM (WArray.get Aligned AAscale U8 a1) l = ok bs ->
             mapM (WArray.get Aligned AAscale U8 a2) l = ok bs.
Proof.
  move=> hu. elim: l => [|i l ih].
  - move=> bs H. move: H. rewrite /=. move=> [<-]. done.
  - move=> bs H. move: H. rewrite /=.
    case h1: (WArray.get Aligned AAscale U8 a1 i) => [b1|e] //=.
    case h2: (mapM (WArray.get Aligned AAscale U8 a1) l) => [bs1|e] //=.
    move=> [<-].
    have hb : WArray.get Aligned AAscale U8 a2 i = ok b1
      by exact: WArray.uincl_get hu h1.
    rewrite hb /=.
    by rewrite (ih _ h2).
Qed.

Lemma encode_val_uincl t v v' bs :
  value_uincl v v' ->
  encode_val t v = ok bs ->
  encode_val t v' = ok bs.
Proof.
  move=> hu; case: t => [| | n | ws] //=.
  - t_xrbindP=> a1 h1.
    move=> hbs.
    have hv : v = Varr a1 by apply: to_arrI h1.
    move: hu; rewrite hv => hu.
    move: hu => /value_uinclE [a2 -> hu2].
    rewrite /encode_val /=.
    have hcast : WArray.cast n a2 = ok a2 by apply: WArray.castK.
    by rewrite hcast /= (mapM_get_uincl hu2 hbs).
  - t_xrbindP=> w1 h1.
    move=> h.
    rewrite -h.
    have h1' : to_word ws v = ok w1 := h1.
    move: h1 => /to_wordI' [ws' [w0 [hle hv hw1]]].
    move: hu; rewrite hv => hu.
    move: hu => /value_uinclE [ws2 [w2 [-> hu2]]].
    rewrite /encode_val /=.
    have htr0 : truncate_word ws w0 = ok w1 by move: h1'; rewrite hv.
    have htr : truncate_word ws w2 = ok w1 by exact: word_uincl_truncate hu2 htr0.
    by rewrite htr.
Qed.

Lemma encode_vals_uincl tys vs vs' bss :
  values_uincl vs vs' ->
  encode_vals tys vs = ok bss ->
  encode_vals tys vs' = ok bss.
Proof.
  move: vs vs' bss. elim: tys => [|t ts ih]; move=> vs vs' bss.
  - case: vs => [|v vs]; case: vs' => [|v' vs'].
    + move=> _ H. by rewrite -(ok_inj H).
    + by move=> H; move: H => /List_Forall2_inv.
    + by move=> H; move: H => /List_Forall2_inv.
    + by move=> _ H; move: H; rewrite /=; done.
  - case: vs => [|v vs]; case: vs' => [|v' vs'].
    + by move=> _ H; move: H; rewrite /=; done.
    + by move=> H; move: H => /List_Forall2_inv.
    + by move=> H; move: H => /List_Forall2_inv.
    + move=> /List_Forall2_inv [hv hvs].
      rewrite /=.
      t_xrbindP=> b1 h1 bss1 hbs <-.
      rewrite (encode_val_uincl hv h1).
      by rewrite (ih _ _ _ hvs hbs).
Qed.

Section READ_WRITE.

  Context {pd : PointerData}.

  Definition read8 (m : mem) (p : pointer) (i : Z) : exec u8 :=
    CoreMem.read m Aligned (p + wrepr Uptr i)%R U8.

  Definition write8 (m : mem) (p : pointer) (i : Z) (b : u8) : exec mem :=
    CoreMem.write m Aligned (p + wrepr Uptr i)%R b.

  Definition read_wseq (m : mem) (p : pointer) (len : Z) : wseq :=
    rdflt [::] (mapM (read8 m p) (ziota 0 len)).

  Definition read_wseq_e (m : mem) (p : pointer) (len : Z) : exec wseq :=
    mapM (read8 m p) (ziota 0 len).

  (* Desreferencia una lista de values segun sus atypes: los arreglos viajan
     como punteros y sus bytes se leen de memoria; las palabras se codifican. *)
  Fixpoint deref_vals (m : mem) (tys : seq atype) (vs : values) : exec (seq wseq) :=
    match tys, vs with
    | [::], [::] => ok [::]
    | t :: ts, v :: vs' =>
        Let bs  := match t with
                   | aword ws    => encode_val (cword ws) v
                   | aarr ws len => Let p := to_pointer v in
                                    read_wseq_e m p (arr_size ws len)
                   | _           => type_error
                   end in
        Let bss := deref_vals m ts vs' in
        ok (bs :: bss)
    | _, _ => type_error
    end.

  Definition write_wseq m p (bs : wseq) : mem :=
    rdflt m (fill_mem m p bs).

End READ_WRITE.

(* Tamaño en bytes de un tipo. *)
Definition csize_of (ty : ctype) :=
  match ty with
  | cword sz => wsize_size sz
  | carr n => n
  | cbool | cint => 1%Z
  end.

Section VAL_IN_MEM.

(* Lectura uniforme de bytes en palabras y arreglos. *)
Definition get_val_byte v off :=
  match v with
  | Vword ws w =>
    if ((0 <=? off) && (off <? wsize_size ws)) then ok (LE.wread8 w off)
    else Error ErrOob
  | Varr _ a => read a Aligned off U8
  |_ => type_error
  end.


Lemma get_val_byte_bound v off w :
  get_val_byte v off = ok w -> 0 <= off /\ off < csize_of (type_of_val v).
Proof.
  case: v => //.
  + move=> len a /=.
    by rewrite -get_read8 => /WArray.get_valid8 /WArray.in_boundP.
  move=> ws w' /=.
  by case: ifP => //; rewrite !zify.
Qed.


Context {pd : PointerData}.

(* El valor [v'] es un puntero a una región de memoria cuyos bytes coinciden
   con los de [v]. *)
Definition value_in_mem m v v' :=
  exists p, v' = Vword p /\
    forall off w, get_val_byte v off = ok w -> read m Aligned (p + wrepr _ off)%R U8 = ok w.


(* Llenar la memoria con los bytes de un arreglo deja ese arreglo en memoria. *)
Lemma value_in_mem_fill m m' n (a : WArray.array n) p bs :
0 <= n -> n < wbase Uptr ->
WArray.fill n bs = ok a ->
fill_mem m p bs = ok m' ->
value_in_mem m' (Varr a) (Vword p).
Proof.
move=> hn0 hnb hfill hfm.
exists p; split=> //.
move=> off w hget.
have [hoff0 hoffn] := get_val_byte_bound (v := Varr a) hget.
have hoffn' : off < n by exact hoffn.
have hoffw : off < wbase Uptr by clear -hoffn' hnb; lia.
have hsz : Z.of_nat (size bs) = n.
  rewrite -(WArray.fill_size hfill).
  exact: (Z2Nat.id n hn0).
move: hget; rewrite /get_val_byte /= (WArray.fill_get8 hfill).
move=> hread.
have hcond : ((0 <=? off) && (off <? n)) = true.
  by apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; clear -hoff0 hoffn'; lia.
move: hread; rewrite hcond => -[<-].
have hbnd : Z.of_nat (size bs) <= wbase Uptr by rewrite hsz; clear -hnb; lia.
rewrite (fill_mem_read8_no_overflow hbnd hfm (conj hoff0 hoffw)).
have hcond2 : ((0 <=? off) && (off <? Z.of_nat (size bs))) = true.
  by apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; clear -hoff0 hoffn' hsz; lia.
by rewrite hcond2.
Qed.


End VAL_IN_MEM.

Section PD.

Context {pd : PointerData}.

Lemma write_wseq_stack_stable {m p bytes} :
  stack_stable m (write_wseq m p bytes).
Proof.
rewrite /write_wseq; case h: fill_mem => //; exact: fill_mem_stack_stable h.
Qed.

Lemma write_wseq_validw_eq m p bytes :
  validw m =3 validw (write_wseq m p bytes).
Proof.
rewrite /write_wseq; case h: fill_mem => [m'|//]; exact: fill_mem_validw_eq h.
Qed.

Lemma write_wseq_disjoint m p bytes al p' ws :
  disjoint_zrange p (Z.of_nat (size bytes)) p' (wsize_size ws) ->
  read m al p' ws = read (write_wseq m p bytes) al p' ws.
Proof.
rewrite /write_wseq; by case h: fill_mem => [m'|//] /(fill_mem_disjoint h).
Qed.

Lemma fill_fill_mem (n : Z) a m p bytes :
  (forall k : Z, 0 <= k < n -> validw m Aligned (p + wrepr _ k)%R U8) ->
  WArray.fill n bytes = ok a ->
  exists m', fill_mem m p bytes = ok m'.
Proof.
move=> hv; rewrite /WArray.fill /WArray.fill_aux /fill_mem.
t_xrbindP=> /eqP hn [? a'] hfold /= ?; subst a'.
elim: bytes m 0 (WArray.empty n) {hn} hv hfold => [|b bytes hind] m z a0 hv /=;
  first by exists m.
t_xrbindP=> _ a' hset <- /hind {}hind.
move: hset => /WArray.set_bound.
rewrite WArray.mk_scale_U8 Z.mul_1_r wsize8 => -[h1 h2 _].
suff [m0 hm0] :
  exists m0, [elaborate write m Aligned (p + wrepr Uptr z)%R b = ok m0 ].
- rewrite hm0; apply: hind => k hk.
  rewrite (write_validw_eq hm0); apply: hv; lia.
apply/writeV.
rewrite /validw /= is_align8 (valid8_validw _ Aligned) andbT /= add_0.
apply: hv; lia.
Qed.

Lemma read_write_wseq bytes (n : positive) a (i : Z) w p m :
  (Zpos n <= wbase Uptr) ->
  (forall k : Z, 0 <= k < n -> validw m Aligned (p + wrepr _ k)%R U8) ->
  WArray.fill n bytes = ok a ->
  read a Aligned i U8 = ok w ->
  read (write_wseq m p bytes) Aligned (p + wrepr Uptr i)%R U8 = ok w.
Proof.
move=> hn hv ha; have [m' hm'] := fill_fill_mem hv ha.
rewrite (WArray.fill_get8 ha) /write_wseq hm' /= (fill_mem_read8 _ hm') /=
  -(WArray.fill_size ha); last lia.
case: andP => // -[/ZleP ? /ZltP ?] <-.
rewrite subE -{2 4 6}(GRing.addr0 p) (GRing.addrC p (wrepr _ _)) GRing.addrKA
  GRing.subr0 wunsigned_repr_small; last lia.
rewrite  positive_nat_Z; case: andP => // -[].
by split; [apply/ZleP|apply/ZltP].
Qed.

(*****************)

Lemma read_write_wseqZ bytes (n : Z) a (i : Z) w p m :
  0 < n ->
  (n <= wbase Uptr) ->
  (forall k : Z, 0 <= k < n -> validw m Aligned (p + wrepr _ k)%R U8) ->
  WArray.fill n bytes = ok a ->
  read a Aligned i U8 = ok w ->
  read (write_wseq m p bytes) Aligned (p + wrepr Uptr i)%R U8 = ok w.
Proof.
  dependent destruction n.
  - intros; intuition auto with *.
  - intro; eapply read_write_wseq.
  - intros; intuition auto with *.  
Qed.

End PD.

End WSEQ.

Section WVEC.

#[local] Coercion Pos.to_nat : positive >-> nat.

Definition wvec (n : nat) : Type := 'rV[u8]_n.
Definition mkwvec (n : nat) (s : seq u8) : wvec n := \row_i nth 0%R s i.
Definition dummy_wvec (n : nat) : wvec n := \row_i 0%R.

Coercion wseq_of_wvec (n : nat) (v : wvec n) : wseq :=
  [seq v ord0 i | i <- enum 'I_n ].

Definition wvec_of_arr (n : positive) (a : WArray.array n) : wvec n :=
  mkwvec n (wseq_of_arr a).

Definition read_wvec
  {_ : PointerData} (m : mem) (p : pointer) (len : positive) : wvec len :=
  mkwvec len (read_wseq m p len).

Definition pad0 (n : positive) (s : wseq) : wseq :=
  nseq (n - size s) 0%R ++ take n s.

Lemma size_wseq_of_wvec n (v : wvec n) : size (wseq_of_wvec v) = n.
Proof. by rewrite /wseq_of_wvec size_map size_enum_ord. Qed.

(* TODO lia used to solve it
Lemma size_pad0 n s : size (pad0 n s) = n.
Proof.
  rewrite /pad0 size_cat size_nseq size_take; case: ifP => ?; lia.
*)

Definition wvec_of_val (n : positive) (v : value) : wvec (Pos.to_nat n) :=
  let d := dummy_wvec n in
  match v with
  | Vword ws w => mkwvec n (pad0 n (split_vec 8 w))
  | Varr _ a => if WArray.cast n a is Ok a' then wvec_of_arr a' else d
  | _ => d
  end.

End WVEC.
