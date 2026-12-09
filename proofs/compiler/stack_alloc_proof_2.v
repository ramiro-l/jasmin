(* This file is the second part of [stack_alloc_proof_1.v] that was split to
   ease the development process.
*)

(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype.
From mathcomp Require Import ssralg.
From mathcomp Require Import word_ssrZ.
From Coq Require Import Uint63.
Require Import psem psem_facts compiler_util.
Require Export stack_alloc stack_alloc_proof_1.
From Coq Require Import Utf8 Lia.
Require Import PeanoNat.
From ITree Require ITree.
Require xrutt xrutt_facts rutt_extras axiom_extras.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Local Open Scope seq_scope.
Local Open Scope Z_scope.

(* When the boolean is set to false, some checks are disable. On the Coq side,
   we want to perform all the checks, so we set it to true.
*)
Notation alloc_fd   := (alloc_fd true).
Notation alloc_i    := (alloc_i true).
Notation alloc_prog := (alloc_prog true).

(* The positional convention drops the first [extern_num_outs rets] arguments
   from the oracle input; this is the definition of [extern_inputs]. *)
Lemma extern_inputs_drop rets args :
  extern_inputs rets args = drop (extern_num_outs rets) args.
Proof. by []. Qed.

Lemma extern_input_values_drop rets vs :
  extern_input_values rets vs = drop (extern_num_outs rets) vs.
Proof. by []. Qed.

Lemma all_drop T (p : T -> bool) n (s : seq T) :
  all p s -> all p (drop n s).
Proof.
  elim: n s => [|n ih] [|x s] //=.
  by move=> /andP [hx hs]; apply: ih.
Qed.

Lemma Forall3_drop A B C (R : A -> B -> C -> Prop) n la lb lc :
  Forall3 R la lb lc -> Forall3 R (drop n la) (drop n lb) (drop n lc).
Proof.
  elim: n la lb lc => [|n ih] la lb lc.
  - by rewrite !drop0.
  - case: la => [|a la']; case: lb => [|b lb']; case: lc => [|c lc'].
    + by move=> _; rewrite !drop_oversize //; constructor.
    + by move=> H; inversion H.
    + by move=> H; inversion H.
    + by move=> H; inversion H.
    + by move=> H; inversion H.
    + by move=> H; inversion H.
    + by move=> H; inversion H.
    move=> /List_Forall3_inv [_ htail].
    by rewrite !drop_cons /=; exact: ih htail.
Qed.
Arguments Forall3_drop {A B C R} n {la lb lc} _.

Lemma mapM2_drop {eT aT bT cT} e (f : aT -> bT -> result eT cT)
    n (la : seq aT) (lb : seq bT) (lc : seq cT) :
  mapM2 e f la lb = ok lc ->
  mapM2 e f (drop n la) (drop n lb) = ok (drop n lc).
Proof.
  move=> /mapM2_Forall3 h.
  apply/mapM2_Forall3.
  exact: (Forall3_drop n h).
Qed.

Lemma truncate_vals_drop tys vs vs' n :
  truncate_vals tys vs = ok vs' ->
  truncate_vals (drop n tys) (drop n vs) = ok (drop n vs').
Proof.
  rewrite /truncate_vals. exact: mapM2_drop.
Qed.

(* The [i]-th array result of a result signature (used to state the size of
   the region written by the [i]-th positional output). *)
Fixpoint nth_aarr (rets : seq atype) (i : nat) : option atype :=
  match rets with
  | [::] => None
  | t :: ts =>
      if is_aarr t then
        match i with O => Some t | S j => nth_aarr ts j end
      else nth_aarr ts i
  end.

(* Decomposition of [vals_of_wseqs] for a word head. *)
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

(* Decomposition of [vals_of_wseqs] for an array head. *)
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

Section INIT.

Variable global_data : seq u8.
Variable global_alloc : seq (var * wsize * Z).

Let glob_size := Z.of_nat (size global_data).

Context
  {wsw : WithSubWord}
  {dc:DirectCall}
  {asm_op : Type}
  {ep : EstateParams}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op}
  {LC : LoopCounter}
  (rip : pointer)
  (no_overflow_glob_size : no_overflow rip glob_size)
  (mglob : Mvar.t (Z * wsize))
  (P : uprog) (ev: @extra_val_t progUnit)
  (hmap : init_map global_alloc global_data (p_globs P) = ok mglob).

Notation gd := (p_globs P).

Lemma ztakeP (A:Type) z (l l1 l2:list A) :
  ztake z l = Some(l1, l2) -> l = l1 ++ l2 /\ size l1 = Z.to_nat z.
Proof.
Local Opaque Pos.to_nat.
  case: z => //= [ [<- <-] // | p ].
  case heq: (ptake p [::] l) => [ [r l2']| //].
  move=> [<- <- {l1 l2}].
  suff : rev [::] ++ l = rev r ++ l2' ∧ size (rev r) = (Pos.to_nat p + size (@nil A))%coq_nat.
  + by rewrite /= Nat.add_0_r.
  elim: p [::] l r l2' heq => /= [p hp | p hp | ] acc l r l2.
  + case: l => // x l.
    case: ptake (hp (x::acc) l) => // -[r1 l21] /(_ _ _ erefl) [h1 h2] /hp [h3 h4].
    rewrite -cat_rcons -rev_cons h1 h3 h4 -(size_rev r1) h2; split => //=.
    by rewrite Pos2Nat.inj_xI; clear; lia.
  + case: ptake (hp acc l) => // -[r1 l21] /(_ _ _ erefl) [h1 h2] /hp [h3 h4].
    rewrite h1 h3 h4 -(size_rev r1) h2; split => //=.
    by rewrite Pos2Nat.inj_xO; clear; lia.
  by case: l => // x l [<- <-]; rewrite rev_cons cat_rcons size_rcons size_rev.
Local Transparent Pos.to_nat.
Qed.

Lemma check_globP data gv tt :
  check_glob data gv = ok tt -> size data = Z.to_nat (size_glob gv) ->
  forall k w, get_val_byte (gv2val gv) k = ok w -> nth 0%R data (Z.to_nat k) = w.
Proof.
  case: gv; rewrite /check_glob.
  + move=> ws s; t_xrbindP => /eqP <- hsz k w /=.
    case:ifP => // ? [] <-.
    rewrite /LE.wread8; f_equal.
    apply (LE.decode_inj (sz:=ws)) => //.
    + by rewrite LE.size_encode.
    by rewrite LE.decodeK.
  move=> p t /=.
  set test := λ (wd : u8) (i : Z),
       match read t Aligned i U8 with
       | ok _ w => if wd == w then ok (i + 1) else Error (E.stk_ierror_no_var "bad decode array eq")
       | Error _ => Error (E.stk_ierror_no_var "bad decode array len")
       end.
  t_xrbindP => z hf _ hsz.
  assert (H : forall data' i l z,
    foldM test i data' = ok z →
    data = l ++ data' →
    Z.of_nat (size l) = i →
    (∀ (k : Z) (w : u8), 0%Z <= k < i -> read t Aligned k U8 = ok w → (data`_(Z.to_nat k))%R = w) →
    ∀ (k : Z) (w : u8), read t Aligned k U8 = ok w → (data`_(Z.to_nat k))%R = w); last first.
  + by move=> hfold hsize; apply (H data 0%Z [::] z) => //; clear; lia.
  move=> {z hf }; elim => [ | w data' hrec] i l z /=.
  + rewrite cats0 => _ <- <- h k w hr.
    have /= hk := @get_val_byte_bound (Varr t) k _ hr.
    by apply h => //; rewrite hsz Z2Nat.id //; clear -hk; lia.
  rewrite {2}/test; t_xrbindP => i'.
  case heq: read => [ wp | ] //.
  case: eqP => [? | //] [?] h heq' hi hr; subst wp i' i.
  apply (hrec _ (rcons l w) _ h).
  + by rewrite cat_rcons.
  + by rewrite size_rcons Nat2Z.inj_succ.
  move=> k w0 hk.
  case (k =P  Z.of_nat (size l)) => [-> | ].
  + by rewrite heq heq' Nat2Z.id => -[<-]; rewrite nth_cat ltnn subnn.
  move=> hneq; apply hr; clear -hk hneq; lia.
Qed.

Lemma init_mapP : forall x1 ofs1 ws1,
  Mvar.get mglob x1 = Some (ofs1, ws1) -> [/\
    ofs1 mod wsize_size ws1 = 0,
    0 <= ofs1 /\ ofs1 + size_slot x1 <= glob_size,
    (forall gv, get_global_value gd x1 = Some gv ->
                forall k w, get_val_byte (gv2val gv) k = ok w ->
                            nth 0%R global_data (Z.to_nat (ofs1 + k)) = w) &
    (forall x2 ofs2 ws2,
      Mvar.get mglob x2 = Some (ofs2, ws2) -> x1 <> x2 ->
      ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1)].
Proof using hmap.
  move: hmap; rewrite /init_map.
  t_xrbindP=> -[[mglob' size] data'] hfold; t_xrbindP => /= _ ? x1 ofs1 ws1 hget; subst mglob'.
  move: hfold x1 ofs1 ws1 hget.
  have : [/\
    0 <= (Mvar.empty (Z * wsize), 0, global_data).1.2,
    (exists l, seq.size l = Z.to_nat (Mvar.empty (Z * wsize), 0, global_data).1.2 /\
       global_data = l ++ (Mvar.empty (Z * wsize), 0, global_data).2) &
    forall x1 ofs1 ws1,
    Mvar.get (Mvar.empty (Z * wsize), 0, global_data).1.1 x1 = Some (ofs1, ws1) -> [/\
    ofs1 mod wsize_size ws1 = 0,
    0 <= ofs1 /\ ofs1 + size_slot x1 <= (Mvar.empty (Z * wsize), 0, global_data).1.2,
    (forall gv, get_global_value gd x1 = Some gv ->
                forall k w, get_val_byte (gv2val gv) k = ok w ->
                            nth 0%R global_data (Z.to_nat (ofs1 + k)) = w) &
    (forall x2 ofs2 ws2,
       Mvar.get (Mvar.empty (Z * wsize), 0, global_data).1.1 x2 = Some (ofs2, ws2) -> x1 <> x2 ->
       ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1)]].
  + by split => //; exists [::].
  elim: global_alloc (Mvar.empty _, 0, global_data).
  + move=> [[mglob0 size0] data0] /= [] ? [l [hsize heq]] hbase2 [???]; subst mglob0 size0 data0.
    move=> ??? /hbase2 [????]; split=> //.
    rewrite /glob_size heq size_cat hsize Nat2Z.inj_add Z2Nat.id //.
    by lia.
  move=> [[x wsx] ofsx] l ih [[mglob0 size0] data0] /= [hbase1 [l0 [heqsz heq]] hbase2].
  t_xrbindP=> -[[mglob1 size1] data1].
  case: ZleP => [h1|//].
  case: eqP => [h2|//].
  case: ZleP => [h3|//].
  case heqt : (ztake (ofsx - size0) data0) => [[rdata ldata] | //].
  case heqt' : (ztake (size_slot x) ldata) => [[vdata data] | //].
  rewrite -/(get_global_value gd x).
  case heqg: (get_global_value gd x) => [gv | //].
  t_xrbindP => /eqP heqszg hcheck ???; subst data1 size1 mglob1.
  apply ih.
  have [? hsz1] := ztakeP heqt; subst data0.
  have [? hsz2] := ztakeP heqt'; subst ldata.
  split=> /=.
  + by lia.
  + exists (l0 ++ rdata ++ vdata).
    rewrite heq -!catA; split => //.
    rewrite !size_cat hsz1 hsz2 heqsz; clear -hbase1 h1 h3.
    do 2![rewrite -Z2Nat.z2nD /GRing.zero/=; [|by apply/ZleP; lia..]].
    lia.
  move=> x1 ofs1 ws1.
  rewrite Mvar.setP.
  case: eqP => [|_].
  + move=> <- [<- <-].
    split=> //.
    + by rewrite -Zland_mod.
    + by lia.
    + rewrite heqg => _ [<-].
      move=> k w hget; rewrite heq.
      have ? := get_val_byte_bound hget.
      rewrite /= Z2Nat.inj_add; last first. + lia. + lia.
      rewrite catA nth_cat.
      have heqo : Z.to_nat ofsx = seq.size (l0 ++ rdata).
      + rewrite size_cat heqsz hsz1 Z2Nat.inj_sub // subnKC //.
        by apply /leP; apply Z2Nat.inj_le => //; lia.
      have /negP/negbTE-> : ~((Z.to_nat ofsx + Z.to_nat k)%coq_nat < seq.size (l0 ++ rdata))%nat.
      + by rewrite -heqo => /ltP; lia.
      rewrite -heqo sub_nmn.
      have hh : seq.size vdata = Z.to_nat (size_glob gv) by rewrite hsz2 heqszg.
      have := check_globP hcheck hh hget.
      rewrite nth_cat.
      have ? : size_glob gv = size_val (gv2val gv) by case: (gv).
      have -> // : (Z.to_nat k < seq.size vdata)%nat.
      by apply/ltP; rewrite Nat2Z.inj_lt hsz2 !Z2Nat.id; lia.
    move=> x2 ofs2 ws2.
    rewrite Mvar.setP.
    case: eqP => [//|_].
    by move=> /hbase2 [_ ? _ _] _; right; lia.
  move=> /hbase2 [????]; split=> //.
  + by lia.
  move=> x2 ofs2 ws2.
  rewrite Mvar.setP.
  case: eqP; last by eauto.
  by move=> <- [<- _] _; left; lia.
Qed.

Lemma init_map_align x1 ofs1 ws1 :
  Mvar.get mglob x1 = Some (ofs1, ws1) -> ofs1 mod wsize_size ws1 = 0.
Proof using hmap. by move=> /init_mapP [? _ _ _]. Qed.

Lemma init_map_bounded x1 ofs1 ws1 :
  Mvar.get mglob x1 = Some (ofs1, ws1) ->
  0 <= ofs1 /\ ofs1 + size_slot x1 <= glob_size.
Proof using hmap. by move=> /init_mapP [_ ? _ _]. Qed.

Lemma init_map_full : forall x gv,
  get_global_value gd x = Some gv ->
  exists ofs ws, Mvar.get mglob x = Some (ofs, ws).
Proof using hmap.
  move: hmap; rewrite /init_map.
  t_xrbindP=> -[[mglob' size] data'] hfold; t_xrbindP => /= /SvD.F.subset_iff hsub ? x gv h; subst mglob'.
  move: hfold.
  have : x \in (map (fun t => t.1.1) global_alloc) \/
         ∃ (ofs : Z) (ws : wsize), Mvar.get (Mvar.empty (Z * wsize), 0, global_data).1.1 x = Some (ofs, ws).
  + left; apply /sv_of_listP/hsub/sv_of_listP.
    by apply: assoc_mem_dom' h.
  elim: global_alloc (Mvar.empty (Z * wsize), 0, global_data) => /=.
  + by move=> p [] // [ofs [ws ?]] [?]; subst p; exists ofs, ws.
  move=> [[ x1 ws] z] glob_alloc ih [[mvar pos] data] hx1.
  t_xrbindP => -[[mvar1 pos1] data1]; case: ZleP => // ?.
  case: ifP => // ?.
  case: ifP => // ?.
  case: ztake => // -[_ data0].
  case: ztake => // -[vdata data2].
  case: assoc => // gv1; t_xrbindP => ?????.
  apply ih; case: hx1.
  + rewrite in_cons => /orP [/eqP | ] /= ?; subst; last by left.
    by right; exists z, ws; rewrite Mvar.setP eqxx.
  move=> ?; subst; right.
  rewrite Mvar.setP; case: eqP => // *; by exists z, ws.
Qed.

Lemma check_globsP g gv :
  get_global_value gd g = Some gv ->
  exists ofs ws,
    Mvar.get mglob g = Some (ofs, ws) /\
    forall k w,
      get_val_byte (gv2val gv) k = ok w ->
      nth 0%R global_data (Z.to_nat (ofs + k)) = w.
Proof using hmap.
  move=> h; move: (h) => /init_map_full [ofs [ws hget]].
  exists ofs, ws; split => //.
  have [_ _ h1 _] := init_mapP hget.
  apply (h1 _ h).
Qed.

Section LOCAL.

Variable sao : stk_alloc_oracle_t.
Variable stack : Mvar.t (Z * wsize).

Hypothesis hlayout : init_stack_layout mglob sao = ok stack.

Lemma init_stack_layoutP :
  [/\ 0 <= sao.(sao_ioff),
      sao.(sao_ioff) <= sao.(sao_size) &
      forall x1 ofs1 ws1,
        Mvar.get stack x1 = Some (ofs1, ws1) -> [/\
          (ws1 <= sao.(sao_align))%CMP,
          ofs1 mod wsize_size ws1 = 0,
          sao.(sao_ioff) <= ofs1 /\ ofs1 + size_slot x1 <= sao.(sao_size),
          (forall x2 ofs2 ws2,
            Mvar.get stack x2 = Some (ofs2, ws2) -> x1 <> x2 ->
            ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1) &
          Mvar.get mglob x1 = None]].
Proof using hlayout.
  move: hlayout; rewrite /init_stack_layout.
  t_xrbindP=> /ZleP hioff -[stack' size] hfold.
  rewrite zify.
  case: ZleP => [hle|//] [?]; subst stack'.
  have: sao.(sao_ioff) <= size /\
    forall x1 ofs1 ws1,
    Mvar.get stack x1 = Some (ofs1, ws1) -> [/\
      (ws1 ≤ sao_align sao)%CMP, ofs1 mod wsize_size ws1 = 0,
      sao.(sao_ioff) <= ofs1 /\ ofs1 + size_slot x1 <= size,
      (forall x2 ofs2 ws2,
        Mvar.get stack x2 = Some (ofs2, ws2) -> x1 <> x2 ->
        ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1) &
      Mvar.get mglob x1 = None];
  last first.
  + move=> [h1 h2]; split => //; first by clear -hle h1; lia.
    by move=> x1 ofs1 ws1 /h2 [?? h ??]; split=> //; clear -hle h; lia.
  move: hfold.
  have: sao.(sao_ioff) <= (Mvar.empty (Z * wsize), sao.(sao_ioff)).2 /\
    forall x1 ofs1 ws1,
    Mvar.get (Mvar.empty (Z * wsize), sao.(sao_ioff)).1 x1 = Some (ofs1, ws1) -> [/\
      (ws1 <= sao.(sao_align))%CMP,
      ofs1 mod wsize_size ws1 = 0,
      sao.(sao_ioff) <= ofs1 /\ ofs1 + size_slot x1 <= (Mvar.empty (Z * wsize), sao.(sao_ioff)).2,
      (forall x2 ofs2 ws2,
        Mvar.get (Mvar.empty (Z * wsize), sao.(sao_ioff)).1 x2 = Some (ofs2, ws2) -> x1 <> x2 ->
        ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1) &
      Mvar.get mglob x1 = None].
  + by split => //=; apply Z.le_refl.
  elim: sao.(sao_slots) (Mvar.empty _, sao.(sao_ioff)).
  + by move=> [stack0 size0] /= hbase [<- <-].
  move=> [[x wsx] ofsx] l ih [stack0 size0] /= [hbase1 hbase2].
  t_xrbindP=> -[stack1 size1].
  case: Mvar.get => //.
  case heq: Mvar.get => //.
  case: ifP => [|//]; rewrite zify => /ZleP h1.
  case: ZleP => [h2|//].
  case: ifP => [h3|//].
  case: eqP => [h4|//].
  move=> [<- <-].
  apply ih.
  split=> /=.
  + by clear -hbase1 h1 h2; lia.
  move=> x1 ofs1 ws1.
  rewrite Mvar.setP.
  case: eqP => [|_].
  + move=> <- [<- <-].
    split=> //.
    + by rewrite -Zland_mod.
    + by clear -hbase1 h1; lia.
    move=> x2 ofs2 ws2.
    rewrite Mvar.setP.
    case: eqP => [|_]; first by congruence.
    by move=> /hbase2 [_ _ h _ _]; clear -h1 h; lia.
  move=> /hbase2 /= [?? h ??]; split=> //.
  + by clear -h1 h2 h; lia.
  move=> x2 ofs2 ws2.
  rewrite Mvar.setP.
  case: eqP; last by eauto.
  by move=> <- [<- _]; clear -h1 h; lia.
Qed.

Lemma init_stack_layout_size_ge0 : 0 <= sao.(sao_size).
Proof using hlayout. by have [+ + _] := init_stack_layoutP; clear; lia. Qed.

Lemma init_stack_layout_stack_align x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) -> (ws1 <= sao.(sao_align))%CMP.
Proof using hlayout. by have [_ _ h] := init_stack_layoutP => /h [? _ _ _ _]. Qed.

Lemma init_stack_layout_align x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) -> ofs1 mod wsize_size ws1 = 0.
Proof using hlayout. by have [_ _ h] := init_stack_layoutP => /h [_ ? _ _ _]. Qed.

Lemma init_stack_layout_bounded_ioff x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) ->
  sao.(sao_ioff) <= ofs1 /\ ofs1 + size_slot x1 <= sao.(sao_size).
Proof using hlayout. by have [_ _ h] := init_stack_layoutP => /h [_ _ ? _ _]. Qed.

Lemma init_stack_layout_bounded x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) ->
  0 <= ofs1 /\ ofs1 + size_slot x1 <= sao.(sao_size).
Proof using hlayout. have [h1 _ h2] := init_stack_layoutP => /h2 [_ _ {}h2 _ _]; clear -h1 h2; lia. Qed.

Lemma init_stack_layout_disjoint x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) ->
  forall x2 ofs2 ws2,
    Mvar.get stack x2 = Some (ofs2, ws2) -> x1 <> x2 ->
    ofs1 + size_slot x1 <= ofs2 \/ ofs2 + size_slot x2 <= ofs1.
Proof using hlayout. by have [_ _ h] := init_stack_layoutP => /h [_ _ _ ? _]. Qed.

Lemma init_stack_layout_not_glob x1 ofs1 ws1 :
  Mvar.get stack x1 = Some (ofs1, ws1) -> Mvar.get mglob x1 = None.
Proof using hlayout. by have [_ _ h] := init_stack_layoutP => /h [_ _ _ _ ?]. Qed.

(* We pack the hypotheses about slots in a record for the sake of simplicity. *)
Record wf_Slots (Slots : Sv.t) Addr (Writable:slot-> bool) Align := {
  wfsl_no_overflow : forall s, Sv.In s Slots -> no_overflow (Addr s) (size_slot s);
  wfsl_disjoint : forall s1 s2, Sv.In s1 Slots -> Sv.In s2 Slots -> s1 <> s2 ->
    Writable s1 -> disjoint_zrange (Addr s1) (size_slot s1) (Addr s2) (size_slot s2);
  wfsl_align : forall s, Sv.In s Slots -> 0 < size_slot s -> is_align (Addr s) (Align s);
  wfsl_not_glob : forall s, Sv.In s Slots -> Writable s ->
    disjoint_zrange rip glob_size (Addr s) (size_slot s)
}.

Variable rsp : pointer.
Hypothesis no_overflow_size : no_overflow rsp sao.(sao_size).
Hypothesis disjoint_zrange_globals_locals :
  disjoint_zrange rip glob_size rsp sao.(sao_size).
Hypothesis rip_align : is_align rip U256.
  (* could be formulated [forall ws, is_align rip ws] (cf. extend_mem) *)
Hypothesis rsp_align : is_align rsp sao.(sao_align).

Definition Slots_slots (m : Mvar.t (Z * wsize)) :=
  SvP.MP.of_list (map fst (Mvar.elements m)).

Lemma in_Slots_slots m s :
  Sv.In s (Slots_slots m) <-> Mvar.get m s <> None.
Proof.
  rewrite /Slots_slots; split.
  + move=> /SvP.MP.of_list_1 /SetoidList.InA_alt.
    move=> [_ [<- /InP /mapP]].
    move=> [[s' ?]] /Mvar.elementsP /= ??; subst s'.
    by congruence.
  move=> hget.
  apply SvP.MP.of_list_1; apply SetoidList.InA_alt.
  exists s; split=> //.
  apply /InP; apply /mapP.
  case heq: (Mvar.get m s) => [ofs_align|//].
  exists (s, ofs_align) => //.
  by apply /Mvar.elementsP.
Qed.

Definition Offset_slots (m : Mvar.t (Z * wsize)) s :=
  match Mvar.get m s with
  | Some (ofs, _) => ofs
  | _ => 0
  end.

Definition Align_slots (m : Mvar.t (Z * wsize)) s :=
  match Mvar.get m s with
  | Some (_, ws) => ws
  | _ => U8
  end.

Definition Slots_globals := Slots_slots mglob.
Definition Addr_globals s := (rip + wrepr _ (Offset_slots mglob s))%R.
Definition Writable_globals (s:slot) := false.
Definition Align_globals := Align_slots mglob.

Definition Slots_locals := Slots_slots stack.
Definition Addr_locals s := (rsp + wrepr _ (Offset_slots stack s))%R.
Definition Writable_locals (s:slot) := true.
Definition Align_locals := Align_slots stack.

Variable params : seq var_i.
Variables vargs1 vargs2 : seq value.
Variable m1 m2 : mem.

Hypothesis Hargs :
  wf_args glob_size rip m1 m2
    (map (omap pp_writable) sao.(sao_params))
    (map (oapp pp_align U8) sao.(sao_params))
    vargs1 vargs2.
Hypothesis Huincl :
  Forall3 (value_eq_or_in_mem m2) sao.(sao_params) vargs1 vargs2.
Hypothesis Hsub :
  Forall3
    (fun opi (x:var_i) v => opi <> None -> subctype (eval_atype x.(vtype)) (type_of_val v))
    sao.(sao_params) params vargs1.

Definition param_tuples :=
  let s := zip params (zip sao.(sao_params) (zip vargs1 vargs2)) in
  pmap (fun '(x, (opi, (v1, v2))) =>
    omap (fun pi => (x.(v_var), (pi, (v1, v2)))) opi) s.

Definition Slots_params := SvP.MP.of_list (map fst param_tuples).

(* For a parameter slot [s], [get_pi] returns the param_info and the two values
   (in the source and in the target) that correspond to it.
*)
Definition get_pi s := assoc param_tuples s.

Definition Addr_params s :=
  match get_pi s with
  | Some (_, (_, Vword sz w)) => if (sz == Uptr)%CMP
                                 then zero_extend Uptr w
                                 else 0%R
  | _                         => 0%R
  end.

Definition Writable_params s :=
  match get_pi s with
  | Some (pi, _) => pi.(pp_writable)
  | None         => false
  end.

Definition Align_params s :=
  match get_pi s with
  | Some (pi, _) => pi.(pp_align)
  | None         => U8
  end.

(* Slots : glob + stack + params *)
Definition Slots :=
  Sv.union Slots_globals (Sv.union Slots_locals Slots_params).

Lemma in_Slots s :
  Sv.In s Slots <->
    Sv.In s Slots_globals \/ Sv.In s Slots_locals \/ Sv.In s Slots_params.
Proof. by rewrite /Slots; rewrite !Sv.union_spec. Qed.

Definition pick_slot A (f_globals f_locals f_params : slot -> A) s :=
  if Sv.mem s Slots_globals then f_globals s
  else if Sv.mem s Slots_locals then f_locals s
  else f_params s.

Definition Addr := pick_slot Addr_globals Addr_locals Addr_params.
Definition Writable := pick_slot Writable_globals Writable_locals Writable_params.
Definition Align := pick_slot Align_globals Align_locals Align_params.

Lemma wunsigned_Addr_globals s ofs ws :
  Mvar.get mglob s = Some (ofs, ws) ->
  0 < size_slot s ->
  wunsigned (Addr_globals s) = wunsigned rip + ofs.
Proof using no_overflow_glob_size hmap.
  clear rsp_align rip_align.
  clear disjoint_zrange_globals_locals.
  move=> hget hpos.
  rewrite /Addr_globals /Offset_slots hget.
  rewrite wunsigned_add //.
  have hbound := init_map_bounded hget.
  move: no_overflow_glob_size; rewrite /no_overflow zify => hover.
  have := wunsigned_range rip.
  by clear -hpos hbound hover; lia.
Qed.

Lemma zbetween_Addr_globals s :
  Sv.In s Slots_globals ->
  0 < size_slot s ->
  zbetween rip glob_size (Addr_globals s) (size_slot s).
Proof using no_overflow_glob_size hmap.
  clear rsp_align rip_align.
  move=> /in_Slots_slots.
  case heq: Mvar.get => [[ofs ws]|//] _.
  move=> hpos.
  rewrite /zbetween !zify (wunsigned_Addr_globals heq hpos).
  have hbound := init_map_bounded heq.
  by clear -hbound; lia.
Qed.

Lemma wunsigned_Addr_locals s ofs ws :
  Mvar.get stack s = Some (ofs, ws) ->
  0 < size_slot s ->
  wunsigned (Addr_locals s) = wunsigned rsp + ofs.
Proof using hlayout no_overflow_size.
  clear disjoint_zrange_globals_locals rsp_align rip_align.
  move=> hget hpos.
  rewrite /Addr_locals /Offset_slots hget.
  rewrite wunsigned_add //.
  have hbound := init_stack_layout_bounded hget.
  move: no_overflow_size; rewrite /no_overflow zify => hover.
  have := wunsigned_range rsp.
  by clear -hpos hbound hover; lia.
Qed.

Lemma zbetween_Addr_locals s :
  Sv.In s Slots_locals ->
  0 < size_slot s ->
  zbetween rsp sao.(sao_size) (Addr_locals s) (size_slot s).
Proof using hlayout no_overflow_size.
  clear rsp_align rip_align.
  move=> /in_Slots_slots.
  case heq: Mvar.get => [[ofs ws]|//] _.
  move=> hpos.
  rewrite /zbetween !zify (wunsigned_Addr_locals heq hpos).
  have hbound := init_stack_layout_bounded heq.
  by clear -hbound; lia.
Qed.

Lemma zbetween_Addr_locals_ioff s :
  wunsigned (rsp + wrepr _ sao.(sao_ioff)) = wunsigned rsp + sao.(sao_ioff) ->
  Sv.In s Slots_locals ->
  0 < size_slot s ->
  zbetween (rsp + wrepr _ sao.(sao_ioff)) (sao.(sao_size) - sao.(sao_ioff)) (Addr_locals s) (size_slot s).
Proof using hlayout no_overflow_size.
  clear rsp_align rip_align.
  move=> hadd /in_Slots_slots.
  case heq: Mvar.get => [[ofs ws]|//] _.
  move=> hpos.
  rewrite /zbetween !zify (wunsigned_Addr_locals heq hpos).
  have hbound := init_stack_layout_bounded_ioff heq.
  rewrite hadd.
  by clear -hbound; lia.
Qed.

Lemma disjoint_globals_locals : disjoint Slots_globals Slots_locals.
Proof using hlayout.
  apply /disjointP => s /in_Slots_slots ? /in_Slots_slots.
  case heq: Mvar.get => [[ofs ws]|//].
  by move /init_stack_layout_not_glob in heq.
Qed.

Lemma pick_slot_globals s :
  Sv.In s Slots_globals ->
  forall A (f_globals f_locals f_params : slot -> A),
  pick_slot f_globals f_locals f_params s = f_globals s.
Proof. by rewrite /pick_slot => /Sv_memP ->. Qed.

Lemma pick_slot_locals s :
  Sv.In s Slots_locals ->
  forall A (f_globals f_locals f_params : slot -> A),
  pick_slot f_globals f_locals f_params s = f_locals s.
Proof using hlayout.
  rewrite /pick_slot.
  case: Sv_memP => [|_].
  + by move /disjointP : disjoint_globals_locals => h /h.
  by move=> /Sv_memP ->.
Qed.


Variable vripn : Ident.ident.
Let vrip0 := {| vtype := spointer; vname := vripn |}.
Variable vrspn : Ident.ident.
Let vrsp0 := {| vtype := spointer; vname := vrspn |}.
Variable vlen : Ident.ident.
Let vxlen0 := {| vtype := spointer; vname := vlen |}.
Variable locals1 : Mvar.t ptr_kind.
Variable rmap1 : region_map.
Variable vnew1 : Sv.t.
Hypothesis hlocal_map : init_local_map vrip0 vrsp0 vxlen0 mglob stack sao = ok (locals1, rmap1, vnew1).
Variable vnew2 : Sv.t.
Variable locals2 : Mvar.t ptr_kind.
Variable rmap2 : region_map.
Variable alloc_params : seq (option sub_region * var_i).
Hypothesis hparams : init_params mglob stack vnew1 locals1 rmap1 sao.(sao_params) params = ok (vnew2, locals2, rmap2, alloc_params).
Definition empty_table :=
  {| bindings := Mvar.empty _; counter := 0; vars := Sv.empty |}.

Lemma uniq_param_tuples : uniq (map fst param_tuples).
Proof using hparams.
  have: uniq (map fst param_tuples) /\
    forall x, x \in map fst param_tuples -> Mvar.get locals1 x = None;
  last by move=> [].
  rewrite /param_tuples.
  move: hparams; rewrite /init_params.
  elim: sao.(sao_params) params vargs1 vargs2 vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params;
    first by move=> [|??] [|??] [|??].
  move=> opi sao_params ih [|x params'] [|varg1 vargs1'] [|varg2 vargs2'] //.
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params' /=.
  t_xrbindP=> -[[[vnew1' locals1'] rmap1'] alloc_param'] _.
  case heq: Mvar.get => //.
  case: opi => [pi|]; last first.
  + by move=> [<- <- <- <-] [[[??]?]?] /ih -/(_ vargs1' vargs2').
  t_xrbindP => _ _ _.
  case: Mvar.get => //.
  case: Mvar.get => //.
  case: Mvar.get => //.
  move=> [_ ? _ _]; subst locals1'.
  move=> [[[_ _] _] _] /ih -/(_ vargs1' vargs2') [ih1 ih2] _ _.
  split=> /=.
  + apply /andP; split=> //.
    apply /negP => /ih2.
    by rewrite Mvar.setP_eq.
  move=> y; rewrite in_cons => /orP.
  case.
  + by move=> /eqP ->.
  move=> /ih2.
  by rewrite Mvar.setP; case: eqP.
Qed.

Lemma in_Slots_params s :
  Sv.In s Slots_params <-> get_pi s <> None.
Proof using hparams.
  rewrite /Slots_params /get_pi SvP.MP.of_list_1 SetoidList.InA_alt.
  split.
  + move=> [] _ [<-] /InP /in_map [[x [opi v]] hin ->].
    by have -> := mem_uniq_assoc hin uniq_param_tuples.
  case heq: assoc => [[pi [v1 v2]]|//] _.
  exists s; split=> //.
  apply /InP; apply /in_map.
  exists (s, (pi, (v1, v2))) => //.
  by apply assoc_mem'.
Qed.

Lemma init_params_not_glob_nor_stack s pi :
  get_pi s = Some pi ->
  Mvar.get mglob s = None /\ Mvar.get stack s = None.
Proof using hparams.
  rewrite /get_pi /param_tuples.
  move: hparams; rewrite /init_params.
  elim: params sao.(sao_params) vargs1 vargs2 vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params;
    first by move=> [|??] [|??] [|??].
  move=> x params' ih [|opi2 sao_params] [|varg1 vargs1'] [|varg2 vargs2'] //.
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params' /=.
  t_xrbindP=> -[[[??]?]?] _.
  case: Mvar.get => //.
  case: opi2 => [pi2|]; last first.
  + by move=> [<- <- <- <-] [[[??]?]?] /ih{}ih _ _; apply ih.
  t_xrbindP => _ _ _.
  case: Mvar.get => //.
  case heq1: Mvar.get => //.
  case heq2: Mvar.get => //.
  move=> _ [[[_ _] _] _] /ih{}ih _ _ /=.
  case: eqP => [-> //|_].
  by apply ih.
Qed.

Lemma get_pi_Forall :
  List.Forall (fun '(x, (opi, (v1, v2))) =>
    forall pi, opi = Some pi -> get_pi x.(v_var) = Some (pi, (v1, v2)))
    (zip params (zip sao.(sao_params) (zip vargs1 vargs2))).
Proof using hparams.
  apply List.Forall_forall.
  move=> [x [opi [v1 v2]]] hin pi ?; subst opi.
  rewrite /get_pi.
  apply: mem_uniq_assoc uniq_param_tuples.
  rewrite /param_tuples.
  have [s1 [s2 ->]] := List.in_split _ _ hin.
  rewrite pmap_cat.
  by apply List.in_app_iff; right; left.
Qed.

Lemma get_pi_size_le s pi v1 v2 :
  get_pi s = Some (pi, (v1, v2)) -> size_slot s <= size_val v1.
Proof using Hsub.
  rewrite /get_pi => -/(assoc_mem' (w:=_)).
  rewrite /param_tuples.
  elim: Hsub vargs2; first by move=> [].
  move=> opi x varg1 sao_params params' vargs1' hsub _ ih [//|varg2 vargs2'].
  case: opi hsub => [pi'|] hsub; last by apply ih.
  move=> [[<- _ <- _] //|]; last by apply ih.
  rewrite -csize_of_eval_atype.
  apply csize_of_le.
  by apply hsub.
Qed.

Lemma get_pi_nth s pi v1 v2 :
  get_pi s = Some (pi, (v1, v2)) ->
  exists k,
    [/\ oseq.onth (map v_var params) k = Some s,
        nth None sao.(sao_params) k = Some pi,
        nth (Vbool true) vargs1 k = v1 &
        nth (Vbool true) vargs2 k = v2].
Proof.
  rewrite /get_pi => -/(assoc_mem' (w:=_)).
  rewrite /param_tuples.
  elim: sao.(sao_params) params vargs1 vargs2; first by move=> [|??] [|??] [|??].
  move=> opi sao_params ih [|x params'] [|varg1 vargs1'] [|varg2 vargs2'] //.
  case: opi => [pi'|].
  + move=> /=.
    case.
    + by move=> [-> -> -> ->]; exists 0%nat.
    by move=> /ih{ih} [k ih]; exists (S k).
  by move=> /ih{ih} [k ih]; exists (S k).
Qed.

Lemma get_pi_wf_arg s pi v1 v2 :
  get_pi s = Some (pi, (v1, v2)) ->
  exists i (p:word Uptr),
    v2 = Vword p /\
    wf_arg_pointer glob_size rip m1 m2
      (map (omap pp_writable) sao.(sao_params))
      vargs1 vargs2 pi.(pp_writable) pi.(pp_align) v1 p i.
Proof using Hargs.
  move=> /get_pi_nth [i [h1 h2 h3 h4]].
  have := Hargs i; rewrite /wf_arg (nth_map None);
    last by apply (nth_not_default h2 ltac:(discriminate)).
  rewrite h2 /= => -[p [heq hargp]].
  exists i, p; split.
  + by rewrite -h4 heq.
  move: hargp.
  rewrite (nth_map None);
    last by apply (nth_not_default h2 ltac:(discriminate)).
  by rewrite h2 h3.
Qed.

Lemma disjoint_globals_params : disjoint Slots_globals Slots_params.
Proof using hparams.
  apply /disjointP => s /in_Slots_slots ? /in_Slots_params.
  case heq: get_pi => [pi|//].
  by have [] := init_params_not_glob_nor_stack heq; congruence.
Qed.

Lemma disjoint_locals_params : disjoint Slots_locals Slots_params.
Proof using hparams.
  apply /disjointP => s /in_Slots_slots ? /in_Slots_params.
  case heq: get_pi => [pi|//].
  by have [] := init_params_not_glob_nor_stack heq; congruence.
Qed.

Lemma pick_slot_params s :
  Sv.In s Slots_params ->
  forall A (f_globals f_locals f_params : slot -> A),
  pick_slot f_globals f_locals f_params s = f_params s.
Proof using hparams.
  rewrite /pick_slot.
  case: Sv_memP => [|_].
  + by move /disjointP : disjoint_globals_params => h /h.
  case: Sv_memP => //.
  by move /disjointP : disjoint_locals_params => h /h.
Qed.

Lemma disjoint_zrange_globals_params :
  forall s, Sv.In s Slots_params -> Writable_params s ->
  disjoint_zrange rip glob_size (Addr_params s) (size_slot s).
Proof using Hargs Hsub hparams.
  move=> s hin hw hgsize hpos.
  have /in_Slots_params := hin.
  case hpi: get_pi => [[pi [varg1 varg2]]|//] _.
  rewrite /Addr_params hpi.
  have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst varg2.
  move: hw; rewrite /Writable_params hpi => hw.
  have {}hpos: 0 < size_val varg1.
  + by have := get_pi_size_le hpi; clear -hpos; lia.
  have := hargp.(wap_writable_not_glob) hw hgsize hpos.
  apply disjoint_zrange_incl_r.
  rewrite eq_refl zero_extend_u.
  by apply: zbetween_le (get_pi_size_le hpi).
Qed.

Hypothesis Hdisjoint_zrange_locals :
  Forall3 (fun opi varg1 varg2 =>
    forall pi, opi = Some pi ->
    forall (p:pointer), varg2 = Vword p ->
    disjoint_zrange rsp sao.(sao_size) p (size_val varg1)) sao.(sao_params) vargs1 vargs2.

Lemma disjoint_zrange_locals_params :
  forall s, Sv.In s Slots_params ->
  disjoint_zrange rsp sao.(sao_size) (Addr_params s) (size_slot s).
Proof using Hargs Hsub hparams Hdisjoint_zrange_locals.
  move=> s hin hlt hpos.
  have /in_Slots_params := hin.
  case hpi: get_pi => [[pi [varg1 varg2]]|//] _.
  rewrite /Addr_params hpi.
  have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst varg2.
  have hle := get_pi_size_le hpi.
  apply (disjoint_zrange_incl_r (zbetween_le _ hle)).
  have [k [hnth1 hnth2 hnth3 hnth4]] := get_pi_nth hpi.
  rewrite -hnth3.
  rewrite eq_refl zero_extend_u.
  have {}hpos: 0 < size_val (nth (Vbool true) vargs1 k).
  + by rewrite hnth3; clear -hpos hle; lia.
  by apply (Forall3_nth Hdisjoint_zrange_locals None (Vbool true) (Vbool true)
    (nth_not_default hnth2 ltac:(discriminate)) _ hnth2 _ hnth4 hlt hpos).
Qed.

Lemma wf_Slots_params :
  wf_Slots Slots_params Addr_params Writable_params Align_params.
Proof using Hargs Hsub hparams.
  split.
  + move=> s /in_Slots_params.
    case hpi: get_pi => [[pi [v1 v2]]|//] _.
    have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst v2.
    have hle := get_pi_size_le hpi.
    rewrite /Addr_params hpi.
    apply: no_overflow_incl hargp.(wap_no_overflow).
    rewrite eq_refl zero_extend_u.
    by apply zbetween_le.
  + move=> sl1 sl2 /in_Slots_params hsl1 /in_Slots_params hsl2 hneq.
    case hpi1: get_pi hsl1 => [[pi1 [v11 v12]]|//] _.
    case hpi2: get_pi hsl2 => [[pi2 [v21 v22]]|//] _.
    have [i1 [hnth11 hnth12 hnth13 hnth14]] := get_pi_nth hpi1.
    have [i2 [hnth21 hnth22 hnth23 hnth24]] := get_pi_nth hpi2.
    have := Hargs i1; rewrite /wf_arg (nth_map None);
      last by apply (nth_not_default hnth12 ltac:(discriminate)).
    rewrite hnth12 /= => -[p1 [hp1 hargp1]].
    have := Hargs i2; rewrite /wf_arg (nth_map None);
      last by apply (nth_not_default hnth22 ltac:(discriminate)).
    rewrite hnth22 /= => -[p2 [hp2 _]].
    rewrite /Writable_params /Addr_params hpi1 hpi2 => hw1.
    rewrite -hnth14 hp1 -hnth24 hp2 eq_refl 2!zero_extend_u.
    have hle1 := get_pi_size_le hpi1.
    have hle2 := get_pi_size_le hpi2.
    move=> hpos1 hpos2.
    apply (disjoint_zrange_incl_l (zbetween_le _ hle1)).
    apply (disjoint_zrange_incl_r (zbetween_le _ hle2)).
    rewrite -hnth13 -hnth23.
    apply (hargp1.(wap_writable_disjoint) hw1 (j:=i2)) => //.
    + congruence.
    + rewrite (nth_map None);
        last by apply (nth_not_default hnth22 ltac:(discriminate)).
      by rewrite hnth22.
    + by rewrite hnth13; clear -hle1 hpos1; lia.
    by rewrite hnth23; clear -hle2 hpos2; lia.
  + move=> s /in_Slots_params + hpos.
    case hpi: get_pi => [[pi [v1 v2]]|//] _.
    have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst v2.
    rewrite /Addr_params /Align_params hpi.
    rewrite eq_refl zero_extend_u.
    apply hargp.(wap_align).
    by have := get_pi_size_le hpi; clear -hpos; lia.
  by apply disjoint_zrange_globals_params.
Qed.

Lemma Haddr_no_overflow : forall s, Sv.In s Slots -> no_overflow (Addr s) (size_slot s).
Proof using no_overflow_glob_size hmap hlayout no_overflow_size Hargs Hsub hparams.
  move=> s hin.
  case: (Z.nonpos_pos_cases (size_slot s)) => [hneg|hpos].
  + rewrite /no_overflow zify.
    have := wunsigned_range (Addr s).
    by clear -hneg; lia.
  move: hin => /in_Slots [hin|[hin|hin]].
  + rewrite /Addr (pick_slot_globals hin).
    apply: no_overflow_incl no_overflow_glob_size.
    by apply zbetween_Addr_globals.
  + rewrite /Addr (pick_slot_locals hin).
    apply: no_overflow_incl no_overflow_size.
    by apply zbetween_Addr_locals.
  rewrite /Addr (pick_slot_params hin).
  by apply wf_Slots_params.
Qed.

Lemma Hdisjoint_writable : forall s1 s2, Sv.In s1 Slots -> Sv.In s2 Slots -> s1 <> s2 ->
  Writable s1 -> disjoint_zrange (Addr s1) (size_slot s1) (Addr s2) (size_slot s2).
Proof using no_overflow_glob_size hmap hlayout no_overflow_size disjoint_zrange_globals_locals Hargs Hsub hparams Hdisjoint_zrange_locals.
  move=> sl1 sl2 hin1 hin2 hneq hw.
  have hover1 := Haddr_no_overflow hin1.
  have hover2 := Haddr_no_overflow hin2.
  move /in_Slots : hin1 => [hin1|[hin1|hin1]].
  + by move: hw; rewrite /Writable (pick_slot_globals hin1).
  + move=> hpos1 hpos2.
    move /in_Slots : hin2 => [hin2|[hin2|hin2]].
    + apply disjoint_zrange_sym.
      apply: disjoint_zrange_incl (disjoint_zrange_globals_locals _ _).
      + rewrite /Addr (pick_slot_globals hin2).
        by apply (zbetween_Addr_globals hin2).
      + rewrite /Addr (pick_slot_locals hin1).
        by apply (zbetween_Addr_locals hin1).
      + move /in_Slots_slots : hin2.
        case heq: Mvar.get => [[ofs ws]|//] _.
        have := init_map_bounded heq.
        by clear -hpos2; lia.
      move /in_Slots_slots : hin1.
      case heq: Mvar.get => [[ofs ws]|//] _.
      have := init_stack_layout_bounded heq.
      by clear -hpos1; lia.
    + split=> //.
      rewrite /Addr (pick_slot_locals hin1) (pick_slot_locals hin2).
      move /in_Slots_slots : hin1.
      case heq1 : Mvar.get => [[ofs1 ws1]|//] _.
      move /in_Slots_slots : hin2.
      case heq2 : Mvar.get => [[ofs2 ws2]|//] _.
      rewrite (wunsigned_Addr_locals heq1 hpos1).
      rewrite (wunsigned_Addr_locals heq2 hpos2).
      have := init_stack_layout_disjoint heq1 heq2 hneq.
      by clear; lia.
    rewrite /Addr (pick_slot_locals hin1) (pick_slot_params hin2).
    apply: disjoint_zrange_incl_l (disjoint_zrange_locals_params hin2 _ hpos2).
    + by apply (zbetween_Addr_locals hin1).
    move /in_Slots_slots : hin1.
    case heq: Mvar.get => [[ofs ws]|//] _.
    have := init_stack_layout_bounded heq.
    by clear -hpos1; lia.
  move /in_Slots : hin2 => [hin2|[hin2|hin2]].
  + rewrite /Addr (pick_slot_params hin1) (pick_slot_globals hin2).
    move=> hpos1 hpos2.
    rewrite /Writable (pick_slot_params hin1) in hw.
    apply disjoint_zrange_sym.
    apply: disjoint_zrange_incl_l (disjoint_zrange_globals_params hin1 hw _ hpos1).
    + by apply (zbetween_Addr_globals hin2).
    move /in_Slots_slots : hin2.
    case heq: Mvar.get => [[ofs ws]|//] _.
    have := init_map_bounded heq.
    by clear -hpos2; lia.
  + rewrite /Addr (pick_slot_params hin1) (pick_slot_locals hin2).
    move=> hpos1 hpos2.
    apply disjoint_zrange_sym.
    apply: disjoint_zrange_incl_l (disjoint_zrange_locals_params hin1 _ hpos1).
    + by apply (zbetween_Addr_locals hin2).
    move /in_Slots_slots : hin2.
    case heq: Mvar.get => [[ofs ws]|//] _.
    have := init_stack_layout_bounded heq.
    by clear -hpos2; lia.
  rewrite /Addr (pick_slot_params hin1) (pick_slot_params hin2).
  rewrite /Writable (pick_slot_params hin1) in hw.
  by apply wf_Slots_params.
Qed.

Lemma Hslot_align : forall s, Sv.In s Slots -> 0 < size_slot s -> is_align (Addr s) (Align s).
Proof using hmap hlayout rip_align rsp_align Hargs Hsub hparams.
  move=> s /in_Slots [hin|[hin|hin]] hpos.
  + rewrite /Addr /Align !(pick_slot_globals hin).
    move /in_Slots_slots : hin.
    case heq: Mvar.get => [[ofs ws]|//] _.
    rewrite /Addr_globals /Offset_slots /Align_globals /Align_slots heq.
    apply is_align_add.
    + apply: is_align_m rip_align.
      by apply wsize_ge_U256.
    rewrite WArray.arr_is_align is_alignE.
    by apply /eqP; apply (init_map_align heq).
  + rewrite /Addr /Align !(pick_slot_locals hin).
    move /in_Slots_slots : hin.
    case heq: Mvar.get => [[ofs ws]|//] _.
    rewrite /Addr_locals /Offset_slots /Align_locals /Align_slots heq.
    apply is_align_add.
    + apply: is_align_m rsp_align.
      by apply (init_stack_layout_stack_align heq).
    rewrite WArray.arr_is_align is_alignE.
    by apply /eqP; apply (init_stack_layout_align heq).
  rewrite /Addr /Align !(pick_slot_params hin).
  by apply wf_Slots_params.
Qed.

Lemma Hwritable_not_glob :
  forall s, Sv.In s Slots -> Writable s ->
  disjoint_zrange rip glob_size (Addr s) (size_slot s).
Proof using hlayout no_overflow_size disjoint_zrange_globals_locals Hargs Hsub hparams.
  move=> s /in_Slots [hin|[hin|hin]].
  + by rewrite /Writable (pick_slot_globals hin).
  + move=> _ hlt hpos.
    apply: disjoint_zrange_incl_r (disjoint_zrange_globals_locals _ _) => //.
    + rewrite /Addr (pick_slot_locals hin).
      by apply (zbetween_Addr_locals hin).
    move /in_Slots_slots : hin.
    case heq: Mvar.get => [[ofs ws]|//] _.
    have := init_stack_layout_bounded heq.
    by clear -hpos; lia.
  rewrite /Writable /Addr !(pick_slot_params hin).
  by apply wf_Slots_params.
Qed.

Lemma Hwf_Slots : wf_Slots Slots Addr Writable Align.
Proof using no_overflow_glob_size hmap hlayout no_overflow_size disjoint_zrange_globals_locals
    rip_align rsp_align Hargs Hsub hparams Hdisjoint_zrange_locals.
  split.
  + by apply Haddr_no_overflow.
  + by apply Hdisjoint_writable.
  + by apply Hslot_align.
  by apply Hwritable_not_glob.
Qed.

Definition lmap locals' vnew' := {|
  vrip := vrip0;
  vrsp := vrsp0;
  vxlen := vxlen0;
  globals := mglob;
  locals := locals';
  vnew := vnew'
|}.

Lemma init_map_wf g ofs ws :
  Mvar.get mglob g = Some (ofs, ws) ->
  wf_global rip Slots Addr Writable Align g ofs ws.
Proof.
  move=> hget.
  have hin: Sv.In g Slots_globals.
  + by apply in_Slots_slots; congruence.
  split=> /=.
  + by apply in_Slots; left.
  + by rewrite /Writable (pick_slot_globals hin).
  + by rewrite /Align (pick_slot_globals hin) /Align_globals /Align_slots hget.
  by rewrite /Addr (pick_slot_globals hin) /Addr_globals /Offset_slots hget.
Qed.

Lemma init_map_wf_rmap vnew' se s1 s2 :
  (forall i, 0 <= i < glob_size ->
    read (emem s2) Aligned (rip + wrepr Uptr i)%R U8 = ok (nth 0%R global_data (Z.to_nat i))) ->
  wf_rmap (lmap (Mvar.empty _) vnew') Slots Addr Writable Align P Sv.empty empty se s1 s2.
Proof using hmap.
  clear rsp_align rip_align.
  clear disjoint_zrange_globals_locals.
  move=> heqvalg.
  split=> //=.
  move=> y sry bytesy vy.
  rewrite /check_gvalid /=.
  case: (@idP (is_glob y)) => // hg.
  case heq: Mvar.get => [[ofs ws]|//] [<- <-].
  rewrite get_gvar_glob // => /get_globalI [v [hv -> hty]].
  split=> // off addr w ok_addr _ ok_w.
  move: ok_addr; rewrite /sub_region_addr /= wrepr0 GRing.addr0 => -[<-].
  have hin: Sv.In y.(gv) Slots_globals.
  + by apply in_Slots_slots; congruence.
  rewrite /Addr (pick_slot_globals hin) /Addr_globals /Offset_slots heq.
  rewrite -GRing.addrA -wrepr_add.
  rewrite heqvalg.
  + f_equal.
    have /check_globsP := hv.
    rewrite heq => -[? [? [[<- _]]]].
    by apply.
  have := init_map_bounded heq.
  have := get_val_byte_bound ok_w; rewrite hty csize_of_eval_atype.
  by clear; lia.
Qed.

Lemma add_alloc_wf_pmap locals1' rmap1' vnew1' x pki locals2' rmap2' vnew2' :
  add_alloc mglob stack (x, pki) (locals1', rmap1', vnew1') = ok (locals2', rmap2', vnew2') ->
  wf_pmap (lmap locals1' vnew1') rsp rip Slots Addr Writable Align ->
  wf_pmap (lmap locals2' vnew2') rsp rip Slots Addr Writable Align.
Proof using hlayout.
  move=> hadd hpmap.
  case: (hpmap) => /= htlen hnew1 hneq1 hneq2 hneq3 hnew2 hnew3 hrip hrsp hglobals hlocals hnew.
  move: hadd => /=.
  case: Sv_memP => [//|hnnew].
  case hregx: Mvar.get => //.
  set wf_pmap := wf_pmap. (* hack due to typeclass interacting badly *)
  t_xrbindP=> {rmap2'} -[[sv pk] rmap2'] hpki [<- _ <-].
  case: pki hpki.
  + move=> s z sc.
    case heq: Mvar.get => [[ofs ws]|//].
    case: ifP => [/and3P []|//].
    rewrite !zify => h1 h2 h3 [<- <- _].
    split=> //=.
    + by move=> y pky; rewrite Mvar.setP; case: eqP => // ?; apply hneq3.
    + move=> y pky.
      rewrite Mvar.setP.
      case: eqP.
      + move=> <- [<-].
        case: sc heq => heq.
        + have hin: Sv.In s Slots_locals.
          + by apply in_Slots_slots; congruence.
          split=> //=.
          + by apply in_Slots; right; left.
          + by rewrite /Writable (pick_slot_locals hin).
          + by rewrite /Align (pick_slot_locals hin) /Align_locals /Align_slots heq.
          by rewrite /Addr (pick_slot_locals hin) /Addr_locals /Offset_slots heq.
        have hin: Sv.In s Slots_globals.
        + by apply in_Slots_slots; congruence.
        split=> //=.
        + by apply in_Slots; left.
        + by rewrite /Writable (pick_slot_globals hin).
        + by rewrite /Align (pick_slot_globals hin) /Align_globals /Align_slots heq.
        by rewrite /Addr (pick_slot_globals hin) /Addr_globals /Offset_slots heq.
      move=> hneq /hlocals.
      case: pky => //=.
      + move=> p [] hty1 hty2 hrip' hrsp' hnew' hneq'.
        split=> //=.
        rewrite /get_local /= => w wr.
        rewrite Mvar.setP.
        case: eqP => //.
        by move=> _; apply hneq'.
      move=> sy ofsy wsy zy yf [] hslot hty hlen hofs hw hal hcmp hal2 haddr hnew' hneq'.
      split=> //=.
      rewrite /get_local /= => w sw ofsw wsw' zw wf.
      rewrite Mvar.setP.
      case: eqP => //.
      by move=> _; apply hneq'.
    move=> y pky.
    rewrite Mvar.setP.
    case: eqP.
    + by move=> <- _.
    by move=> _; apply hnew.
  + move=> p.
    case harr: is_aarr => //=.
    case: Sv_memP => [//|hnnew2].
    case heq0: Mvar.get => //.
    case hty: convertible => [|//] /= [<- <- _].
    split=> //=.
    + by apply SvD.F.add_2.
    + move=> y pky; rewrite Mvar.setP; case: eqP => ?; last by apply hneq3.
      by move=> [?] ?; subst y p pky; elim hnnew2.
    + by apply SvD.F.add_2.
    + by apply SvD.F.add_2.
    + move=> y pky.
      rewrite Mvar.setP.
      case: eqP.
      + move=> <- [<-].
        split=> //=.
        + by congruence.
        + by congruence.
        + by apply SvD.F.add_1.
        rewrite /get_local /= => w wr.
        rewrite Mvar.setP.
        case: eqP => //.
        by move=> hneq /hlocals /wfr_new /=; congruence.
      move=> hneq /hlocals.
      case: pky => //=.
      + move=> p' [] /= hty1 hty2 hrip' hrsp' hnew' hneq'.
        split=> //=.
        + by apply SvD.F.add_2.
        rewrite /get_local /= => w wr.
        rewrite Mvar.setP.
        case: eqP.
        + by move=> _ [<-]; congruence.
        by move=> _; apply hneq'.
      move=> sy ofsy wsy zy yf [] hslot hty' hlen hofs hw hal hcmp hal2 haddr hnew' hneq'.
      split=> //=.
      + by apply SvD.F.add_2.
      move=> w sw ofsw wsw' zw wf.
      rewrite /get_local /= Mvar.setP.
      case: eqP => //.
      by move=> _; apply hneq'.
    move=> y pky.
    rewrite Mvar.setP.
    case: eqP.
    + move=> <- _.
      have ?: x <> p.
      + move=> ?; subst x.
        move: hty.
        by move /is_aarrP: harr => [ws [n ->]].
      by move=> /SvD.F.add_3; auto.
    move=> ? /[dup] ? /hnew ?.
    have ?: p <> y by congruence.
    by move=> /SvD.F.add_3; auto.
  move=> s z f.
  case harr: is_aarr => //.
  case heq: Mvar.get => [[ofs ws]|//].
  case: Sv_memP => [//|hnnew2].
  case: eqP => [//|hneq0].
  case heqf: Mvar.get => //.
  case: ifP => [/and5P []|//].
  move=> h1.
  rewrite !zify.
  move=> h2 /eqP; rewrite (Zland_mod _ Uptr) => h3 h4 h5 [<- <- _].
  split=> //=.
  + by apply SvD.F.add_2.
  + by move=> y pky; rewrite Mvar.setP; case: eqP => // ?; apply hneq3.
  + by apply SvD.F.add_2.
  + by apply SvD.F.add_2.
  + move=> y pky.
    rewrite Mvar.setP.
    case: eqP.
    + move=> <- [<-].
      have hin: Sv.In s Slots_locals.
      + by apply in_Slots_slots; congruence.
      split=> //=.
      + by apply in_Slots; right; left.
      + by rewrite /Writable (pick_slot_locals hin).
      + by rewrite /Align (pick_slot_locals hin) /Align_locals /Align_slots heq.
      + by rewrite WArray.arr_is_align is_alignE; apply /eqP.
      + by rewrite /Addr (pick_slot_locals hin) /Addr_locals /Offset_slots heq.
      + by apply SvD.F.add_1.
      move=> w sw ofsw wsw' zw wf.
      rewrite /get_local /= Mvar.setP.
      case: eqP => //.
      by move=> _ /hlocals /wfs_new /=; congruence.
    move=> hneq /hlocals.
    case: pky => //=.
    + move=> p [] hty1 hty2 hrip' hrsp' hnew' hneq'.
      split=> //=.
      + by apply SvD.F.add_2.
      move=> w wr /=.
      rewrite /get_local /= Mvar.setP.
      case: eqP => //.
      by move=> _; apply hneq'.
    move=> sy ofsy wsy zy yf [] /= hslot hty' hlen hofs hw hal hcmp hal2 haddr hnew' hneq'.
    split=> //=.
    + by apply SvD.F.add_2.
    move=> w sw ofsw wsw' zw wf.
    rewrite /get_local /= Mvar.setP.
    case: eqP.
    + by move=> _ [_ _ _ _ <-]; congruence.
    by move=> _; apply hneq'.
  move=> y pky.
  rewrite Mvar.setP.
  case: eqP.
  + move=> <- _.
    by move=> /SvD.F.add_3; auto.
  move=> ? /[dup] ? /hnew ?.
  have ?: f <> y by congruence.
  by move=> /SvD.F.add_3; auto.
Qed.

Lemma add_alloc_wf_rmap locals1' rmap1' vnew1' x pki locals2' rmap2' vnew2' vars vme s2 :
  wf_pmap (lmap locals1' vnew1') rsp rip Slots Addr Writable Align ->
  add_alloc mglob stack (x, pki) (locals1', rmap1', vnew1') = ok (locals2', rmap2', vnew2') ->
  let: s1 := {| emem := m1; evm := Vm.init |} in
  wf_rmap (lmap locals1' vnew1') Slots Addr Writable Align P vars rmap1' vme s1 s2 ->
  wf_rmap (lmap locals2' vnew2') Slots Addr Writable Align P vars rmap2' vme s1 s2.
Proof using hlayout.
  move=> hpmap hadd hrmap.
  case: (hrmap) => hwfsr hwfst hvarsz hvarss hval hptr.
  move: hadd => /=.
  case: Sv_memP => [//|hnnew].
  case hregx: Mvar.get => //.
  set wf_rmap := wf_rmap. (* hack due to typeclass interacting badly *)
  t_xrbindP=> {rmap2'} -[[sv pk] rmap2'] hpki [<- <- <-].
  case: pki hpki.
  + move=> s z sc.
    case heq: Mvar.get => [[ofs ws]|//].
    case: ifP => [/and3P []|//].
    rewrite !zify => h1 h2 h3 [<- <- <-].
    case: sc heq => heq.
    + split.
      + move=> y sry.
        rewrite Mvar.setP.
        case: eqP.
        + move=> <- [<-].
          have hin: Sv.In s Slots_locals.
          + by apply in_Slots_slots; congruence.
          split; last first.
          + eexists; first by reflexivity.
            split=> //.
            by rewrite csize_of_eval_atype.
          split.
          + by apply in_Slots; right; left.
          + by rewrite /Writable (pick_slot_locals hin).
          by rewrite /Align (pick_slot_locals hin) /Align_locals /Align_slots heq.
        by move=> _; apply hwfsr.
      + by apply: wfr_STATUS_set_move_status hwfst.
      + apply wfr_VARS_ZONE_set_move => //.
        rewrite /wf_vars_zone /= /read_slice /= /read_e /=.
        by clear; SvD.fsetdec.
      + by apply wfr_VARS_STATUS_set_move_status.
      + move=> y sry statusy vy /check_gvalid_set_move [].
        + move=> [hg ? _ _]; subst x.
          rewrite get_gvar_nglob; last by apply /negP.
          rewrite /get_var /= Vm.initP; t_xrbindP => /is_defined_undef_addr [len] hlen <-.
          split; rewrite hlen => // off addr w _ _ /=; rewrite WArray.get_empty.
          by case: ifP.
        by move=> [] _; apply hval.
      move=> y sry.
      rewrite /get_local /=.
      rewrite !Mvar.setP.
      case: eqP.
      + move=> _ [<-].
        by eexists; split; first by reflexivity.
      move=> hneq /hptr [pky [hly hpky]].
      exists pky; split=> //.
      case: pky hly hpky => //= sy ofsy wsy csy yf hly hpky.
      rewrite /check_stack_ptr get_var_status_set_move_status /=.
      case: eqP => //=.
      case: eqP => //.
      by have /wf_locals /wfs_new /= := hly; congruence.
    split=> //.
    move=> y sry /hptr.
    rewrite /get_local /= => -[pky [hly hpky]].
    exists pky; split=> //.
    rewrite Mvar.setP.
    by case: eqP; first by congruence.
  + move=> p.
    case harr: is_aarr => //=.
    case: Sv_memP => [//|hnnew2].
    case heq0: Mvar.get => //.
    case hty: convertible => [|//] /= [<- <- <-].
    split=> //=.
    move=> y sry /hptr.
    rewrite /get_local /= => -[pky [hly hpky]].
    exists pky; split=> //.
    rewrite Mvar.setP.
    by case: eqP; first by congruence.
  move=> s cs f.
  case harr: is_aarr => //.
  case heq: Mvar.get => [[ofs ws]|//].
  case: Sv_memP => [//|hnnew2].
  case: eqP => [//|hneq0].
  case heqf: Mvar.get => //.
  case: ifP => [/and5P []|//].
  move=> h1.
  rewrite !zify.
  move=> h2 /eqP; rewrite (Zland_mod _ Uptr) => h3 h4 h5 [<- <- <-].
  split=> //.
  move=> y sry /hptr.
  rewrite /get_local /= => -[pky [hly hpky]].
  exists pky; split=> //.
  rewrite Mvar.setP.
  by case: eqP; first by congruence.
Qed.

Lemma init_local_map_wf_pmap :
  wf_pmap (lmap locals1 vnew1) rsp rip Slots Addr Writable Align.
Proof using hlayout hlocal_map.
  move: hlocal_map; rewrite /init_local_map.
  set wf_pmap := wf_pmap. (* hack due to typeclass interacting badly *)
  t_xrbindP=> /eqP hneq1 /eqP hneq2 -[[locals1' rmap1'] vnew1'] hfold [???];
    subst locals1' rmap1' vnew1'.
  move: hfold.
  have: wf_pmap (lmap (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).1.1
                      (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).2) rsp rip
                      Slots Addr Writable Align.
  + split=> //=.
    + by apply SvD.F.add_1.
    + by apply/SvD.F.add_2/SvD.F.add_1.
    + by do 2 apply SvD.F.add_2; apply SvD.F.add_1.
    by apply init_map_wf.
  elim: sao.(sao_alloc) (Mvar.empty _, _, _).
  + by move=> /= [[locals0 rmap0] vnew0] ? [<- _ <-].
  move=> [x pki] l ih [[locals0 rmap0] vnew0] /= hpmap.
  t_xrbindP=> -[[locals1' rmap1'] vnew1'] halloc.
  apply ih.
  by apply (add_alloc_wf_pmap halloc hpmap).
Qed.

Lemma init_local_map_wf_rmap vme s2 :
  let: s1 := {| emem := m1; evm := Vm.init |} in
  (forall i, 0 <= i < glob_size ->
    read (emem s2) Aligned (rip + wrepr Uptr i)%R U8 = ok (nth 0%R global_data (Z.to_nat i))) ->
  wf_rmap (lmap locals1 vnew1) Slots Addr Writable Align P Sv.empty rmap1 vme s1 s2.
Proof using hmap hlayout hlocal_map.
  clear rsp_align rip_align.
  move=> heqvalg.
  move: hlocal_map; rewrite /init_local_map.
  set wf_rmap := wf_rmap. (* hack due to typeclass interacting badly *)
  t_xrbindP=> /eqP hneq1 /eqP hneq2 -[[locals1' rmap1'] vnew1'] hfold [???]; subst locals1' rmap1' vnew1'.
  move: hfold.
  have: wf_pmap (lmap (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).1.1
                      (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).2) rsp rip
                      Slots Addr Writable Align
     /\ wf_rmap (lmap (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).1.1
                      (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).2)
                Slots Addr Writable Align P Sv.empty (Mvar.empty ptr_kind, empty, Sv.add vxlen0 (Sv.add vrip0 (Sv.add vrsp0 Sv.empty))).1.2
            vme {| emem := m1; evm := Vm.init |} s2.
  + split.
    + split=> //=.
      + by apply/SvD.F.add_1.
      + by apply/SvD.F.add_2/SvD.F.add_1.
      + by apply/SvD.F.add_2/SvD.F.add_2/SvD.F.add_1.
      by apply init_map_wf.
    by apply init_map_wf_rmap.
  elim: sao.(sao_alloc) (Mvar.empty _, _, _).
  + by move=> /= [[locals0 rmap0] vnew0] [??] [<- <- <-].
  move=> [x pki] l ih [[locals0 rmap0] vnew0] /= [hpmap hrmap].
  t_xrbindP=> -[[locals1' rmap1'] vnew1'] halloc.
  apply ih.
  split.
  + by apply (add_alloc_wf_pmap halloc hpmap).
  by apply (add_alloc_wf_rmap hpmap halloc hrmap).
Qed.

Lemma init_param_wf_pmap vnew1' locals1' rmap1' sao_param (param:var_i) vnew2' locals2' rmap2' alloc_param :
  init_param mglob stack (vnew1', locals1', rmap1') sao_param param =
    ok (vnew2', locals2', rmap2', alloc_param) ->
  wf_pmap (lmap locals1' vnew1') rsp rip Slots Addr Writable Align ->
  wf_pmap (lmap locals2' vnew2') rsp rip Slots Addr Writable Align.
Proof.
  move=> hparam hpmap.
  case: (hpmap) => /= htlen hnew1 hneq1 hneq2 hneq3 hnew2 hnew3 hrip hrsp hglobals hlocals hnew.
  move: hparam => /=.
  set wf_pmap := wf_pmap. (* hack due to typeclass interacting badly *)
  t_xrbindP=> /Sv_memP hnnew.
  case heq: Mvar.get => //.
  case: sao_param => [pi|[<- <- _ _] //].
  t_xrbindP=> hregty /Sv_memP hnnew2 harrty.
  case heq1: Mvar.get => //.
  case heq2: Mvar.get => //.
  case heq3: Mvar.get => //.
  move=> [<- <- _ _].
  split=> //=.
  + by apply SvD.F.add_2.
  + move=> y pky; rewrite Mvar.setP; case: eqP => ?; last by apply hneq3.
    by move=> [?] h; subst y pky; elim hnnew2; rewrite -h.
  + by apply SvD.F.add_2.
  + by apply SvD.F.add_2.
  + move=> y pky.
    rewrite Mvar.setP.
    case: eqP.
    + move=> <- [<-] /=.
      split=> //=.
      + by congruence.
      + by congruence.
      + by apply SvD.F.add_1.
      move=> w wr.
      rewrite /get_local /= Mvar.setP.
      case: eqP => //.
      by move=> _ /hlocals /wfr_new /=; congruence.
    move=> ? /hlocals.
    case: pky => //=.
    + move=> p [] /= hty1 hty2 hrip' hrsp' hnew' hneq'.
      split=> //=.
      + by apply SvD.F.add_2.
      move=> w wr.
      rewrite /get_local /= Mvar.setP.
      case: eqP.
      + by move=> _ [<-]; congruence.
      by move=> _; apply hneq'.
    move=> sy ofsy wsy zy yf [] /= hslot hty' hlen hofs hw hal hcmp hal2 haddr hnew' hneq'.
    split=> //=.
    + by apply SvD.F.add_2.
    move=> w sw ofsw wsw' zw wf.
    rewrite /get_local /= Mvar.setP.
    case: eqP => //.
    by move=> _; apply hneq'.
  move=> y pky.
  rewrite Mvar.setP.
  case: eqP.
  + move=> <- _.
    have ?: param.(v_var) <> pi.(pp_ptr).
    + move=> h.
      move: hregty; rewrite -h.
      by move /is_aarrP : harrty => [ws [n ->]].
    by move=> /SvD.F.add_3; auto.
  move=> ? /[dup] ? /hnew ?.
  have ?: pi.(pp_ptr) <> y by congruence.
  by move=> /SvD.F.add_3; auto.
Qed.

Lemma valid_state_init_param wdb table rmap vme m0 s1 s2 vnew1' locals1' sao_param (param:var_i) vnew2' locals2' rmap2' alloc_param :
  wf_pmap (lmap locals1' vnew1') rsp rip Slots Addr Writable Align ->
  valid_state (lmap locals1' vnew1') glob_size rsp rip Slots Addr Writable Align P table rmap vme m0 s1 s2 ->
  init_param mglob stack (vnew1', locals1', rmap) sao_param param = ok (vnew2', locals2', rmap2', alloc_param) ->
  forall s1' varg1 varg2,
    write_var wdb param varg1 s1 = ok s1' ->
    (forall pi, sao_param = Some pi -> get_pi param = Some (pi, (varg1, varg2))) ->
    value_eq_or_in_mem (emem s2) sao_param varg1 varg2 ->
    exists2 s2',
      write_var wdb alloc_param.2 varg2 s2 = ok s2' &
      valid_state (lmap locals2' vnew2') glob_size rsp rip Slots Addr Writable Align P (remove_binding table param) rmap2' vme m0 s1' s2'.
Proof using hparams.
  clear rsp_align rip_align no_overflow_size.
  move=> hpmap hvs hparam.
  have hpmap2 := init_param_wf_pmap hparam hpmap.
  move: hparam => /=.
  t_xrbindP=> /Sv_memP hnnew.
  case heq1: Mvar.get => [//|].
  case: sao_param => [pi|]; last first.
  + move=> [<- <- <- <-] /=.
    move=> s1' varg1 varg2 hw _ ->.
    move/write_varP: hw => [-> hdb h] /=.
    rewrite (write_var_truncate hdb h).
    by (eexists; first by reflexivity); apply valid_state_set_var.
  t_xrbindP=> hty1 /Sv_memP hnnew2 /is_aarrP [ws [n hty2]].
  case heq2: Mvar.get => //.
  case heq3: Mvar.get => //.
  case heq4: Mvar.get => //.
  move=> [? ? <- <-]; subst vnew2' locals2'.
  move=> s1' varg1 varg2 hw /(_ _ refl_equal) hpi [w [? hread]]; subst varg2 => /=.
  have hvpi: type_of_val (Vword w) = eval_atype (vtype pi.(pp_ptr)) by rewrite (convertible_eval_atype hty1).
  eexists; first by apply: write_var_eq_type => //=; rewrite /DB /= orbT.
  set valid_state := valid_state. (* hack due to typeclass interacting badly *)
  move /write_varP: hw => [-> hdb h].
  set sr := sub_region_full _ _.
  have hin: Sv.In sr.(sr_region).(r_slot) Slots_params.
  + by apply in_Slots_params => /=; congruence.
  have hwf: wf_sub_region Slots Writable Align vme sr (carr (arr_size ws n)).
  + split.
    + split=> /=.
      + by apply in_Slots; right; right.
      + by rewrite /Writable (pick_slot_params hin) /Writable_params hpi.
      + by rewrite /Align (pick_slot_params hin) /Align_params hpi.
    eexists; first by reflexivity.
    split=> /=.
    + by rewrite -csize_of_eval_atype hty2 /=; clear; lia.
    by clear; lia.
  have haddr: sub_region_addr Addr vme sr = ok w.
  + rewrite /sub_region_addr /= wrepr0 GRing.addr0.
    rewrite /Addr (pick_slot_params hin) /= /Addr_params hpi.
    by rewrite eq_refl zero_extend_u.
  have := h; rewrite {1}hty2 => /vm_truncate_valEl; rewrite -{1}hty2 /= => -[a1 heq htreq].
  apply: (valid_state_set_move_regptr hpmap2) => //; last first.
  + split; rewrite htreq; last by rewrite /= hty2.
    rewrite /eq_sub_region_val_read haddr => off _ w' [<-] _ ok_w'.
    by apply hread; rewrite heq.
  + by rewrite /truncatable heq hty2 /= eqxx.
  + by rewrite /get_local /= Mvar.setP_eq.
  + rewrite /wf_vars_zone /= /read_slice /= /read_e /=.
    by clear; SvD.fsetdec.
  + by rewrite hty2.
  case:(hvs) => hvalid hdisj hincl hincl2 hunch hrip hrsp heqvm hwft hwfr heqmem hglobv htop.
  split=> //.
  + move=> x /=;rewrite Mvar.setP.
    case: eqP => // ? hlx hnnew3; apply heqvm => // ?.
    by apply hnnew3; apply Sv.add_spec; right.
  case: (hwfr) => hwfsr hwfst hvarsz hvarss hval hptr; split=> //.
  move=> y sry /hptr.
  rewrite /get_local /= => -[pky [hly hpky]].
  exists pky; split=> //.
  rewrite Mvar.setP.
  by case: eqP => //; congruence.
Qed.

Lemma init_params_wf_pmap :
  wf_pmap (lmap locals2 vnew2) rsp rip Slots Addr Writable Align.
Proof using hlayout hlocal_map hparams.
  move: hparams.
  set wf_pmap := wf_pmap. (* hack due to typeclass interacting badly *)
  have := init_local_map_wf_pmap.
  elim: sao.(sao_params) params vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params.
  + by move=> [|//] ??????? hbase [<- <- _ _].
  move=> opi sao_params ih [//|param params'].
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params' hpmap.
  rewrite /init_params /=.
  apply rbindP => -[[[vnew1' locals1'] rmap1'] alloc_param] hparam.
  t_xrbindP=> -[[[??]?]?] /ih{}ih [<- <- _] _.
  apply ih.
  by apply (init_param_wf_pmap hparam).
Qed.

Lemma incl_table_merge_table_l table1 table2 :
  incl_table (merge_table table1 table2) table1.
Proof.
  apply /and3P; split=> /=.
  + apply /Mvar.inclP => x.
    rewrite Mvar.map2P //.
    case: Mvar.get => [e1|//].
    case: Mvar.get => [e2|//].
    by case: ifP.
  + case: ifP.
    + move=> _.
      apply /lebP.
      by clear; lia.
    move=> /lebP hle; apply /lebP.
    by clear -hle; lia.
  apply Sv.subset_spec.
  by clear; SvD.fsetdec.
Qed.

Lemma incl_table_merge_table_r table1 table2 :
  incl_table (merge_table table1 table2) table2.
Proof.
  apply /and3P; split=> /=.
  + apply /Mvar.inclP => x.
    rewrite Mvar.map2P //.
    case: Mvar.get => [e1|//].
    case: Mvar.get => [e2|//].
    by case: ifP.
  + case: ifP => //.
    move=> _.
    apply /lebP.
    by clear; lia.
  apply Sv.subset_spec.
  by clear; SvD.fsetdec.
Qed.

Lemma wf_table_incl table1 table2 vme vm :
  incl_table table2 table1 ->
  wft_VARS table2 ->
  wf_table table1 vme vm ->
  wf_table table2 vme vm.
Proof.
  move=> /and3P [hincl _ hsubset] hvars2 [hvars1 hdef1 hsem1].
  split=> //.
  + move: hsubset => /Sv.subset_spec hsubset.
    move=> x /hsubset.
    by apply hdef1.
  move=> x e2 v hget2 ok_v.
  have /Mvar.inclP /(_ x) := hincl.
  rewrite hget2.
  case hget1: Mvar.get => [e1|//].
  move=> /eqP ->.
  by apply (hsem1 _ _ _ hget1 ok_v).
Qed.

Lemma wft_VARS_merge_table table1 table2 :
  wft_VARS table1 ->
  wft_VARS table2 ->
  wft_VARS (merge_table table1 table2).
Proof.
  move=> hvars1 hvars2 x e /=.
  rewrite Mvar.map2P //.
  case he1: Mvar.get => [e1|//].
  case he2: Mvar.get => [e2|//].
  case: eqP => // ? [?]; subst e1 e2.
  have := hvars1 _ _ he1.
  have := hvars2 _ _ he2.
  by clear; SvD.fsetdec.
Qed.

Lemma valid_state_init_params wdb vme m0 vm1 vm2 :
  let: s1 := {| emem := m1; evm := vm1 |} in
  let: s2 := {| emem := m2; evm := vm2 |} in
  valid_state (lmap locals1 vnew1) glob_size rsp rip Slots Addr Writable Align P empty_table rmap1 vme m0 s1 s2 ->
  forall s1',
    write_vars wdb params vargs1 s1 = ok s1' ->
    exists2 s2',
      write_vars wdb (map snd alloc_params) vargs2 s2  = ok s2' &
      valid_state (lmap locals2 vnew2) glob_size rsp rip Slots Addr Writable Align P empty_table rmap2 vme m0 s1' s2'.
Proof using hlayout Huincl hlocal_map hparams.
  clear rsp_align rip_align no_overflow_size.
  move=> hvs.
  have {hvs}:
     wf_pmap (lmap locals1 vnew1) rsp rip Slots Addr Writable Align /\
     valid_state (lmap locals1 vnew1) glob_size rsp rip Slots Addr Writable Align P empty_table rmap1 vme m0
        {| emem := m1; evm := vm1 |} {| emem := m2; evm := vm2 |}.
  + split=> //.
    by apply init_local_map_wf_pmap.
  elim: Huincl params get_pi_Forall vnew1
    locals1 rmap1 vnew2 locals2 rmap2 alloc_params hparams vm1 vm2.
  + move=> [|//] _ ??????? [<- <- <- <-] vm1 vm2 [_ hvs] _ [<-].
    by eexists.
  move=> opi varg1 varg2 sao_params vargs1' vargs2' heqinmem _ ih [//|x params'].
  move=> /= /List_Forall_inv [hpi hforall].
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params'.
  rewrite /init_params /=.
  apply: rbindP=> -[[[vnew1' locals1'] rmap1'] alloc_param] hparam.
  t_xrbindP=> -[[[??]?]?] /ih{}ih [<- <- <-] <- vm1 vm2 [hpmap hvs].
  move=> s1'' s1' hs1' hs1''.
  have [//|s2' hs2' hvs'] := valid_state_init_param hpmap hvs hparam hs1' _ heqinmem.
  rewrite /= hs2'.
  move: hs1' hs2'.
  rewrite /write_var.
  t_xrbindP=> /= vm1' hvm1' ? vm2' hvm2' ?; subst s1' s2'.
  have hpmap' := init_param_wf_pmap hparam hpmap.
  (* TODO: could this be (the consequence of) a more generic lemma? *)
  have {}hvs':
    valid_state (lmap locals1' vnew1') glob_size rsp rip Slots Addr Writable Align P empty_table rmap1' vme m0
      {| emem := m1; evm := vm1' |} {| emem := m2; evm := vm2' |}.
  + case:(hvs') => hvalid hdisj hincl hincl2 hunch hrip hrsp heqvm hwft hwfr heqmem hglobv htop.
    split=> //.
    case: hwft => hvars hdef hsem.
    by split.
  have [//|s2'' hs2'' hvs''] := ih _ _ _ (conj hpmap' hvs') _ hs1''.
  rewrite hs2''.
  by eexists.
Qed.

Lemma init_param_alloc_param se vnew1' locals1' rmap1' sao_param (param:var_i) vnew2' locals2' rmap2' alloc_param :
  init_param mglob stack (vnew1', locals1', rmap1') sao_param param = ok (vnew2', locals2', rmap2', alloc_param) ->
  forall varg1 varg2,
    (forall pi, sao_param = Some pi -> get_pi param = Some (pi, (varg1, varg2))) ->
    forall sr addr,
      fst alloc_param = Some sr ->
      sub_region_addr Addr se sr = ok addr ->
      varg2 = Vword addr.
Proof using Hargs hparams.
  rewrite /init_param.
  t_xrbindP=> _.
  case: Mvar.get => //.
  case: sao_param => [pi|].
  + t_xrbindP => _ _ _.
    case: Mvar.get => //.
    case: Mvar.get => //.
    case: Mvar.get => //.
    move=> [_ _ _ <-] /=.
    move=> varg1 varg2 /(_ _ refl_equal) hpi sr addr [<-].
    rewrite /sub_region_addr /= wrepr0 GRing.addr0 => -[<-].
    have hin: Sv.In param Slots_params.
    + by apply in_Slots_params; congruence.
    rewrite /Addr (pick_slot_params hin) /Addr_params hpi.
    have [_ [p [-> _]]] := get_pi_wf_arg hpi.
    by rewrite eq_refl zero_extend_u.
  by move=> [_ _ _ <-].
Qed.

Lemma init_params_alloc_params se :
  List.Forall2
    (fun osr varg2 =>
      forall sr addr,
        osr = Some sr ->
        sub_region_addr Addr se sr = ok addr ->
        varg2 = Vword addr)
    (map fst alloc_params) vargs2.
Proof using Hargs Huincl hparams.
  have [hsize1 hsize2] := Forall3_size Huincl.
  elim: sao.(sao_params) vargs1 vargs2 hsize1 hsize2 params get_pi_Forall
    vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params hparams.
  + move=> [|//] [|//] _ _ [|//] _ ??????? [_ _ _ <-].
    by constructor.
  move=> opi sao_params ih [//|varg1 vargs1'] [//|varg2 vargs2'] /= [/ih{}ih] [/ih{}ih] [//|param params'].
  move=> /List_Forall_inv [hpi hforall].
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params'.
  rewrite /init_params /=.
  apply: rbindP=> -[[[vnew1' locals1'] rmap1'] alloc_param] hparam.
  t_xrbindP=> -[[[??]?]?] /ih{}ih _ <- /=.
  constructor; last by apply ih.
  by apply (init_param_alloc_param hparam hpi).
Qed.

Lemma init_params_alloc_params_not_None :
  List.Forall2 (fun osr opi => osr <> None -> opi <> None) (map fst alloc_params) sao.(sao_params).
Proof using hparams.
  elim: sao.(sao_params) params vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params hparams.
  + move=> [|//] ??????? [_ _ _ <-].
    by constructor.
  move=> opi sao_params ih [//|x params'].
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params'.
  rewrite /init_params /=.
  apply: rbindP=> -[[[vnew1' locals1'] rmap1'] alloc_param] hparam.
  t_xrbindP=> -[[[??]?]?] /ih{}ih _ <- /=.
  constructor=> //.
  move: hparam.
  t_xrbindP=> _.
  case: Mvar.get => //.
  case: opi => [//|].
  by move=> [_ _ _ <-].
Qed.

Lemma init_params_aarr :
  List.Forall2 (fun opi (x:var_i) => opi <> None -> is_aarr x.(vtype)) sao.(sao_params) params.
Proof using hparams.
  elim: sao.(sao_params) params vnew1 locals1 rmap1 vnew2 locals2 rmap2 alloc_params hparams.
  + by move=> [|//] _ _ _ _ _ _ _ _.
  move=> opi sao_params ih [//|x params'].
  move=> vnew0 locals0 rmap0 vnew2' locals2' rmap2' alloc_params'.
  rewrite /init_params /=.
  apply: rbindP=> -[[[vnew1' locals1'] rmap1'] alloc_param] hparam.
  t_xrbindP=> -[[[_ _] _] _] /ih{}ih _ _.
  constructor=> //.
  move: hparam.
  t_xrbindP=> _.
  case: Mvar.get => //.
  case: opi => [pi|//].
  by t_xrbindP.
Qed.

(* [m2] is (at least) [m1] augmented with data [data] at address [rip]. *)
Record extend_mem (m1 m2:mem) (rip:pointer) (data:seq u8) := {
  em_no_overflow : no_overflow rip (Z.of_nat (size data));
    (* [rip] is able to store a block large enough *)
  em_align       : is_align rip U256;
    (* [rip] is 32-bytes aligned (and thus is 1,2,4,8,16-bytes aligned) *)
    (* could be formulated, [forall ws, is_align rip ws] *)
  em_read_old8   : forall p, validw m1 Aligned p U8 -> read m1 Aligned p U8 = read m2 Aligned p U8;
    (* [m2] contains [m1] *)
  em_fresh       : forall p, validw m1 Aligned p U8 -> disjoint_zrange rip (Z.of_nat (size data)) p (wsize_size U8);
   (* the bytes in [rip; rip + Z.of_nat (size data) - 1] are disjoint from the valid bytes of [m1] *)
  em_valid       : forall p, validw m1 Aligned p U8 || between rip (Z.of_nat (size data)) p U8 -> validw m2 Aligned p U8;
    (* [m2] contains at least [m1] and [rip; rip + Z.of_nat (size data) - 1] *)
  em_read_new    : forall i, 0 <= i < Z.of_nat (size data) ->
                     read m2 Aligned (rip + wrepr _ i)%R U8 = ok (nth 0%R data (Z.to_nat i))
    (* the memory at address [rip] contains [data] *)
}.

(* TODO: should we assume init_stk_state = ok ... as section hypothesis and reason about it,
   it would in particular ease the proof of params <> locals, since we would have the properties
   of alloc_stack_spec to reason with. The advantages are not clear. For now, I leave it like this.
*)
(* cf. init_stk_stateI in merge_varmaps_proof *)
Lemma init_stk_state_valid_state ws sz' m3 :
  extend_mem m1 m2 rip global_data ->
  alloc_stack_spec m2 ws sao.(sao_size) sao.(sao_ioff) sz' m3 ->
  rsp = top_stack m3 ->
  vripn <> vrspn ->
  let s1 := {| evm := Vm.init; emem := m1 |} in
  let s2 := {| emem := m3; evm :=
       Vm.init.[vrsp0 <- Vword rsp ]
              .[vrip0 <- Vword rip ] |} in
  valid_state (lmap locals1 vnew1) glob_size rsp rip Slots Addr Writable Align
    P empty_table rmap1 Vm.init m2 s1 s2.
Proof using no_overflow_glob_size hmap hlayout no_overflow_size Hargs Hsub hlocal_map hparams.
  clear disjoint_zrange_globals_locals rsp_align rip_align.
  move=> hext hass hrsp hneq /=.
  constructor=> //=.
  + move=> s w hin hb.
    case: (Z.nonpos_pos_cases (size_slot s)) => [hneg|hpos].
    + by exfalso; move: hb; rewrite /between /zbetween wsize8 !zify; clear -hneg; lia.
    rewrite hass.(ass_valid); apply /orP.
    case /in_Slots : hin => [hin|[hin|hin]].
    + left.
      apply hext.(em_valid).
      apply /orP; right.
      apply: zbetween_trans hb.
      rewrite /Addr (pick_slot_globals hin).
      by apply (zbetween_Addr_globals hin hpos).
    + right.
      apply: zbetween_trans hb.
      rewrite /Addr (pick_slot_locals hin).
      have := (ass_add_ioff hass). rewrite -{1 2}hrsp => hadd.
      have := zbetween_Addr_locals_ioff hadd hin hpos.
      by rewrite hrsp.
    left.
    have /in_Slots_params := hin.
    case hpi: get_pi => [[pi [v1 v2]]|//] _.
    have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst v2.
    apply hargp.(wap_valid).
    apply: zbetween_trans hb.
    rewrite /Addr (pick_slot_params hin) /Addr_params hpi.
    rewrite eq_refl zero_extend_u.
    by apply (zbetween_le _ (get_pi_size_le hpi)).
  + move=> s w hin hvalid.
    case /in_Slots : hin => [hin|[hin|hin]].
    + rewrite /Addr (pick_slot_globals hin).
      move=> hpos _.
      apply (disjoint_zrange_incl_l (zbetween_Addr_globals hin hpos)).
      apply: (hext.(em_fresh) hvalid) => //.
      move /in_Slots_slots : hin.
      case heq: Mvar.get => [[??]|//] _.
      have := init_map_bounded heq.
      by lia.
    + rewrite /Addr (pick_slot_locals hin).
      move=> hpos _.
      apply: (disjoint_zrange_incl_l (zbetween_Addr_locals hin hpos)).
      have hvalid2: validw m2 Aligned w U8.
      + apply hext.(em_valid).
        by rewrite hvalid.
      have hdisj := hass.(ass_fresh) hvalid2.
      split.
      + by apply no_overflow_size.
      + by apply is_align_no_overflow; apply is_align8.
      by rewrite hrsp; apply or_comm.
    have /in_Slots_params := hin.
    case hpi: get_pi => [[pi [v1 v2]]|//] _.
    have [i [p [? hargp]]] := get_pi_wf_arg hpi; subst v2.
    move=> hpos _.
    have {}hpos: 0 < size_val v1.
    + by have := get_pi_size_le hpi; clear -hpos; lia.
    apply: disjoint_zrange_incl_l (hargp.(wap_fresh) hvalid hpos erefl).
    rewrite /Addr (pick_slot_params hin) /Addr_params hpi.
    rewrite eq_refl zero_extend_u.
    by apply (zbetween_le _ (get_pi_size_le hpi)).
  + move=> p hvalid.
    rewrite hass.(ass_valid); apply /orP; left.
    by apply hext.(em_valid); apply /orP; left.
  + move=> p hvalid.
    by rewrite hass.(ass_valid); apply /orP; left.
  + by move=> p hvalid1 hvalid2 hdisj; apply hass.(ass_read_old8).
  + by rewrite Vm.setP_eq /= cmp_le_refl orbT.
  + rewrite Vm.setP_neq; first by rewrite Vm.setP_eq /= cmp_le_refl orbT.
    by apply/eqP;rewrite /vrip0 /vrsp0; congruence.
  + move=> x /= hget hnnew.
    rewrite !Vm.setP_neq //; apply /eqP.
    + by have /rsp_in_new /= := init_local_map_wf_pmap; congruence.
    by have /rip_in_new /= := init_local_map_wf_pmap; congruence.
  + split=> //=.
    by move=> ? /Sv.empty_spec.
  + apply init_local_map_wf_rmap.
    move=> i hi /=.
    rewrite -hass.(ass_read_old8); first by apply hext.(em_read_new).
    apply hext.(em_valid); apply /orP; right.
    apply: between_byte hi.
    + by apply hext.(em_no_overflow).
    by apply zbetween_refl.
  + move=> w hvalid.
    rewrite -hass.(ass_read_old8); first by apply hext.(em_read_old8).
    by apply hext.(em_valid); apply /orP; left.
  + move=> p hb.
    by apply hext.(em_valid); apply /orP; right.
Qed.

(* It is not clear whether we should use the size of the value [varg1] or the
   size of the corresponding parameter [x] in this definition. Initially,
   we used the latter, but at one point it seemed easier to use the former.
   Since several proofs have been reworked since, this choice could be rethought.
   At least, it works with the current formulation.
*)
Definition disjoint_from_writable_param p wptr varg1 varg2 :=
  forall p2, wptr = Some true -> varg2 = @Vword Uptr p2 ->
  disjoint_zrange p2 (size_val varg1) p (wsize_size U8).

(* [disjoint_from_writable_params] correctly captures the notion of being
   disjoint from writable param slots
*)
Lemma disjoint_from_writable_params_param_slots p :
  Forall3 (disjoint_from_writable_param p)
    (map (omap pp_writable) sao.(sao_params)) vargs1 vargs2 ->
  forall s, Sv.In s Slots_params -> Writable_params s ->
  disjoint_zrange (Addr_params s) (size_slot s) p (wsize_size U8).
Proof using Hargs Hsub hparams.
  move=> hdisj s hin.
  have /in_Slots_params := hin.
  case hpi: get_pi => [[pi [v1 v2]]|//] _.
  have [_ [p2 [? _]]] := get_pi_wf_arg hpi; subst v2.
  rewrite /Writable_params /Addr_params hpi => hw.
  move=> hpos _.
  have [i [hnth1 hnth2 hnth3 hnth4]] := get_pi_nth hpi.
  have hi := nth_not_default hnth2 ltac:(discriminate).
  have := Forall3_nth hdisj None (Vbool true) (Vbool true);
    rewrite size_map => /(_ _ hi).
  rewrite (nth_map None) //.
  rewrite hnth2 /= hw hnth3 hnth4.
  have {}hpos: 0 < size_val v1.
  + by have := get_pi_size_le hpi; clear -hpos; lia.
  move=> /(_ _ refl_equal refl_equal hpos erefl).
  apply disjoint_zrange_incl_l.
  rewrite eq_refl zero_extend_u.
  apply: zbetween_le.
  by apply: get_pi_size_le hpi.
Qed.

(* If p is [disjoint_from_writable_params] and from local variables, it is
   disjoint from all writable params.
*)
Corollary disjoint_from_writable_params_all_slots p :
  Forall3 (disjoint_from_writable_param p)
    (map (omap pp_writable) sao.(sao_params)) vargs1 vargs2 ->
  disjoint_zrange rsp sao.(sao_size) p (wsize_size U8) ->
  forall s, Sv.In s Slots -> Writable s ->
  disjoint_zrange (Addr s) (size_slot s) p (wsize_size U8).
Proof using hlayout no_overflow_size Hargs Hsub hparams.
  move=> hdisj1 hdisj2 s hin hw.
  case /in_Slots : hin => [hin|[hin|hin]].
  + by move: hw; rewrite /Writable (pick_slot_globals hin).
  + rewrite /Addr (pick_slot_locals hin).
    move=> hpos _.
    apply (disjoint_zrange_incl_l (zbetween_Addr_locals hin hpos)).
    apply hdisj2 => //.
    move /in_Slots_slots : hin.
    case heq: Mvar.get => [[??]|//] _.
    have := init_stack_layout_bounded heq.
    by clear -hpos; lia.
  rewrite /Writable (pick_slot_params hin) in hw.
  rewrite /Addr (pick_slot_params hin).
  by apply (disjoint_from_writable_params_param_slots hdisj1).
Qed.

End LOCAL.

Lemma valid_state_extend_mem pmap rsp Slots Addr Writable Align table rmap se m0 s1 s2 :
  wf_Slots Slots Addr Writable Align ->
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap se m0 s1 s2 ->
  extend_mem (emem s1) (emem s2) rip global_data ->
  forall table' rmap' se' s1' s2',
    valid_state pmap glob_size rsp rip Slots Addr Writable Align P table' rmap' se' m0 s1' s2' ->
    validw (emem s1) =3 validw (emem s1') ->
    validw (emem s2) =3 validw (emem s2') ->
    extend_mem (emem s1') (emem s2') rip global_data.
Proof.
  move=> hwf hvs hext table' rmap' se' s1' s2' hvs' hvalideq1 hvalideq2.
  case:(hext) => hover halign hold hfresh hvalid hnew.
  split=> //=.
  + exact: vs_eq_mem hvs'.
  + by move=> p hvalidp; apply hfresh; rewrite hvalideq1.
  + by move=> p; rewrite -hvalideq1 -hvalideq2; apply hvalid.
  move=> i hi.
  have hb: between rip glob_size (rip + wrepr _ i)%R U8.
  + apply: between_byte hi => //.
    by apply zbetween_refl.
  have hvalid0: validw m0 Aligned (rip + wrepr _ i)%R U8.
  + exact: vs_glob_valid.
  have hlt: 0 < glob_size.
  + by clear -hi; lia.
  have hnvalid1: ~ validw (emem s1) Aligned (rip + wrepr _ i)%R U8.
  + move=> /hfresh /(_ hlt erefl).
    by apply zbetween_not_disjoint_zrange.
  have hdisjoint: forall s, Sv.In s Slots -> Writable s ->
    disjoint_zrange (Addr s) (size_slot s) (rip + wrepr Uptr i) (wsize_size U8).
  + move=> s hin hw hpos _.
    apply disjoint_zrange_sym.
    apply (disjoint_zrange_incl_l hb).
    by apply hwf.(wfsl_not_glob).
  rewrite -hnew // -vs_unchanged //; last by rewrite -hvalideq1.
  exact: vs_unchanged.
Qed.

Section PROC.

Variable (P' : sprog).
Hypothesis P'_globs : P'.(p_globs) = [::].

Context
  (shparams : slh_lowering.sh_params)
  (hshparams : slh_lowering_proof.h_sh_params shparams)
  (saparams : stack_alloc_params)
  (hsaparams : h_stack_alloc_params saparams).

Context
  (is_move_op : asm_op_t -> bool)
  (fresh_var_ident  : v_kind -> Uint63.int -> string -> atype -> Ident.ident)
  (pp_sr : sub_region -> pp_error).

Context
  (is_move_opP :
    forall op vx v,
      is_move_op op ->
      exec_sopn (Oasm op) [:: vx ] = ok v ->
      values_uincl v [:: vx ]).

Local Lemma clone_ty : forall x n, vtype (clone fresh_var_ident x n) = vtype x.
Proof. by []. Qed.

Notation alloc_fd   := (alloc_fd shparams saparams is_move_op fresh_var_ident pp_sr P).
Notation alloc_i    := (alloc_i shparams saparams is_move_op fresh_var_ident pp_sr).
Notation alloc_prog := (alloc_prog shparams saparams is_move_op fresh_var_ident pp_sr).

Variable (local_alloc : funname -> stk_alloc_oracle_t).
Hypothesis Halloc_fd : forall fn fd,
  get_fundef P.(p_funcs) fn = Some fd ->
  exists2 fd', alloc_fd P'.(p_extra) mglob local_alloc fn fd = ok fd' &
               get_fundef P'.(p_funcs) fn = Some fd'.

(* RAnone -> export function (TODO: rename RAexport?) *)
Definition enough_size m sao :=
  let sz := sao_frame_size sao in
  allocatable_stack m (sao.(sao_max_size) - sz).

Record wf_sao rsp m sao := {
  wf_sao_size     : enough_size m sao;
  wf_sao_align    : is_align rsp sao.(sao_align);
}.

Lemma stack_stable_wf_sao rsp m1 m2 sao :
  stack_stable m1 m2 ->
  wf_sao rsp m1 sao ->
  wf_sao rsp m2 sao.
Proof.
  move=> hss [hsize halign]; split=> //.
  rewrite /enough_size /allocatable_stack.
  by rewrite -(ss_top_stack hss) -(ss_limit hss).
Qed.

Section SYNTACTIC_INVARIANTS.

(* We prove four properties for which we don't need semantics :
   - wft_VARS
   - wfr_VARS_ZONE
   - wfr_VARS_STATUS
   - inclusion of table.(vars)

   We need these to justify the merge. In the proofs involving the merge, we
   have semantical hypothesis about one argument only. We need some info on the
   other argument to be able to conclude.
*)

Definition wf_table_vars table rmap :=
  [/\ wft_VARS table, wfr_VARS_ZONE (vars table) rmap & wfr_VARS_STATUS (vars table) rmap].

Context (pmap : pos_map) (sao : stk_alloc_oracle_t).

Let Pi_r (i:instr_r) :=
  forall table1 rmap1 table2 rmap2 ii c2,
  alloc_i pmap local_alloc P sao (table1, rmap1) (MkI ii i) = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).

Let Pi (i:instr) :=
  forall table1 rmap1 table2 rmap2 c2,
  alloc_i pmap local_alloc P sao (table1, rmap1) i = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).

Let Pc (c1:cmd) :=
  forall table1 rmap1 table2 rmap2 c2,
  fmapM (alloc_i pmap local_alloc P sao) (table1, rmap1) c1 = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).

Local Lemma Wmk i ii: Pi_r i -> Pi (MkI ii i).
Proof. by move=> Hi ?????; apply Hi. Qed.

Local Lemma Wnil : Pc [::].
Proof. by move=> ????? /= [<- <- _]; split. Qed.

Local Lemma Wcons i c:  Pi i -> Pc c -> Pc (i::c).
Proof.
  move=> Hi Hc table1 rmap1 table2 rmap2 c2 /=.
  t_xrbindP=> -[[table1' rmap1'] ?] /Hi{}Hi [[{}table2 {}rmap2] ?] /Hc{}Hc /= [<- <-] _ hvars1.
  have [hvars1' hsubset1] := Hi hvars1.
  have [hvars2 hsubset2] := Hc hvars1'.
  split=> //.
  by clear -hsubset1 hsubset2; SvD.fsetdec.
Qed.

Lemma wft_VARS_remove_binding_lval table r :
  wft_VARS table ->
  wft_VARS (remove_binding_lval table r).
Proof.
  case: r => //=.
  + move=> x hwft y ey /=.
    rewrite Mvar.removeP.
    case: eqP => // _.
    by apply hwft.
  + move=> _ _ _ x _ hwft y ey /=.
    rewrite Mvar.removeP.
    case: eqP => // _.
    by apply hwft.
  move=> _ _ _ x _ hwft y ey /=.
  rewrite Mvar.removeP.
  case: eqP => // _.
  by apply hwft.
Qed.

Lemma wft_VARS_remove_binding_lvals table rs :
  wft_VARS table ->
  wft_VARS (remove_binding_lvals table rs).
Proof.
  elim: rs table => [//|r rs ih] table /= hvars.
  by apply /ih /wft_VARS_remove_binding_lval.
Qed.

(* cf. set_lvE in propagate_inline_proof *)
Lemma update_tableE table r oe :
  (exists x e, [/\ r = Lvar x, oe = Some e & update_table table r oe = table_set_var table x e])
  \/ update_table table r oe = table.
Proof.
  case: oe => [e|] /=; last by right.
  case: r => /=; try by move=> >; right.
  move=> x.
  by left; exists x, e.
Qed.

Lemma wft_VARS_table_set_var table x e :
  Sv.Subset (read_e e) table.(vars) ->
  wft_VARS table ->
  wft_VARS (table_set_var table x e).
Proof.
  move=> hsubset hvars1 y ey /=.
  rewrite Mvar.setP.
  case: eqP => _.
  + by move=> [<-].
  by apply hvars1.
Qed.

Local Lemma Wasgn r t ty e: Pi_r (Cassgn r t ty e).
Proof.
  move=> table1 rmap1 table2 rmap2 ii c2 /=.
  case: is_aarr.
  + t_xrbindP=> -[[{}table2 {}rmap2] i] hinit [<- <- _] [hvars1 hvarsz1 hvarss1].
    suff: wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).
    + move=> [[hvars2 hvarsz2 hvarss2] hsubset].
      rewrite /wf_table_vars remove_binding_lval_vars.
      do 2!split=> //.
      by apply wft_VARS_remove_binding_lval.
    move: hinit; rewrite /alloc_array_move_init.
    case: ifP => _.
    + case: r => // x.
      t_xrbindP=> sr /get_sub_regionP hsr <- <- _.
      do 2!split=> //.
      + by apply (wfr_VARS_ZONE_set_move (hvarsz1 _ _ hsr) hvarsz1).
      by apply wfr_VARS_STATUS_set_move_status.
    rewrite /alloc_array_move.
    t_xrbindP=> -[[[[[table1' sry] statusy]?]?]?] htable1'.
    have [hvars1' hsubset1 sry_vars statusy_vars]: [/\
      wft_VARS table1',
      Sv.Subset table1.(vars) table1'.(vars),
      wf_vars_zone table1'.(vars) (sr_zone sry) &
      wf_vars_status table1'.(vars) statusy].
    + case: e htable1' => //=.
      + t_xrbindP=> y vpky hkindy.
        case: vpky hkindy => [vpky|//] hkindy.
        t_xrbindP=> -[sry' statusy'] /(get_gsub_region_statusP hkindy) hgvalidy.
        t_xrbindP=> _ _ <- <- <- _ _ _.
        split=> //.
        + by apply (check_gvalid_wf_vars_zone hvarsz1 hgvalidy).
        by apply (check_gvalid_wf_vars_status hvarss1 hgvalidy).
      t_xrbindP=> aa ws len y e vpky hkindy.
      case: vpky hkindy => [vpky|//] hkindy.
      t_xrbindP=> -[sry' statusy'] /(get_gsub_region_statusP hkindy) hgvalidy.
      t_xrbindP=> -[table1'' e1] /get_symbolic_of_pexprP hsym.
      case hsub: sub_region_status_at_ofs => [sry'' statusy''].
      t_xrbindP=> _ _ _ _ <- <- <- _ _ _.
      have hsubset := symbolic_of_pexpr_subset_vars hsym hvars1.
      have hsubset' := symbolic_of_pexpr_subset_read hsym hvars1.
      split=> //.
      + by apply (wft_VARS_symbolic_of_pexpr hsym hvars1).
      + apply: sub_region_status_at_ofs_wf_vars_zone hsub.
        + apply (subset_vars_wf_vars_zone hsubset).
          by apply (check_gvalid_wf_vars_zone hvarsz1 hgvalidy).
        + have := @mk_ofs_int_vars aa ws e1.
          by clear -hsubset'; SvD.fsetdec.
        rewrite /read_e /=.
        by clear; SvD.fsetdec.
      + apply: sub_region_status_at_ofs_wf_vars_status hsub.
        apply (subset_vars_wf_vars_status hsubset).
        by apply (check_gvalid_wf_vars_status hvarss1 hgvalidy).
    have hvarsz1': wfr_VARS_ZONE table1'.(vars) rmap1.
    + move=> ?? /hvarsz1.
      by apply (subset_vars_wf_vars_zone hsubset1).
    have hvarss1': wfr_VARS_STATUS table1'.(vars) rmap1.
    + move=> ??.
      apply (subset_vars_wf_vars_status hsubset1).
      by apply hvarss1.
    case: r => //.
    + move=> x.
      have hvarsz1'': wfr_VARS_ZONE table1'.(vars) (set_move rmap1 x sry statusy).
      + by apply wfr_VARS_ZONE_set_move.
      have hvarss1'': wfr_VARS_STATUS table1'.(vars) (set_move rmap1 x sry statusy).
      + by apply wfr_VARS_STATUS_set_move_status.
      case: get_local => [pk|//].
      case: pk.
      + t_xrbindP=> _ _ _ _ _ _ <- <- _.
        by split.
      + t_xrbindP=> _ _ _ <- <- _.
        by split.
      move=> ?????.
      case: ifP => _.
      + move=> [<- <- _].
        by split.
      t_xrbindP=> _ _ <- <- _.
      do 2!split=> //=.
      apply wfr_VARS_STATUS_set_word_status => //.
      rewrite /wf_vars_zone /= /read_slice /= /read_e /=.
      by clear; SvD.fsetdec.
    move=> aa ws len x e'.
    case: get_local => [_|//].
    t_xrbindP=> -[srx statusx] /get_sub_region_statusP [hsrx ->].
    t_xrbindP=> -[table1'' e1] /get_symbolic_of_pexprP hsym.
    case hsub: sub_region_status_at_ofs => [srx' statusx'].
    t_xrbindP=> _ <- <- _.
    have hsubset2 := symbolic_of_pexpr_subset_vars hsym hvars1'.
    have hsubset' := symbolic_of_pexpr_subset_read hsym hvars1'.
    split=> /=; last by clear -hsubset1 hsubset2; SvD.fsetdec.
    split.
    + by apply (wft_VARS_symbolic_of_pexpr hsym hvars1').
    + move=> ?? /hvarsz1'.
      by apply (subset_vars_wf_vars_zone hsubset2).
    apply wfr_VARS_STATUS_set_move_status => //.
    + apply wf_vars_status_insert_status.
      + apply (subset_vars_wf_vars_status hsubset2).
        by apply hvarss1'.
      + by apply (subset_vars_wf_vars_status hsubset2).
      + have := @mk_ofs_int_vars aa ws e1.
        by clear -hsubset'; SvD.fsetdec.
      + rewrite /read_e /=.
        by clear; SvD.fsetdec.
      move=> ??.
      apply (subset_vars_wf_vars_status hsubset2).
      by apply hvarss1'.
  t_xrbindP=> ote hsym.
  case hote: (match ote with | Some _ => _ | _ => _ end) => [table1' oe].
  t_xrbindP=> _ _ [{}rmap2 r2] hlval <- <- _.
  move=> [hvars1 hvarsz1 hvarss1].
  have [hvars1' hsubset hread]: [/\
    wft_VARS table1',
    Sv.Subset table1.(vars) table1'.(vars) &
    forall e, oe = Some e -> Sv.Subset (read_e e) table1'.(vars)].
  + case: ote hote hsym => [[table e']|] [<- <-] hsym; last by split.
    split.
    + by apply (wft_VARS_symbolic_of_pexpr hsym hvars1).
    + by apply (symbolic_of_pexpr_subset_vars hsym hvars1).
    move=> _ [<-].
    by apply (symbolic_of_pexpr_subset_read hsym hvars1).
  have hvarsz1': wfr_VARS_ZONE table1'.(vars) rmap1.
  + move=> ?? /hvarsz1.
    by apply (subset_vars_wf_vars_zone hsubset).
  have hvarss1': wfr_VARS_STATUS table1'.(vars) rmap1.
  + move=> ??.
    apply (subset_vars_wf_vars_status hsubset).
    by apply hvarss1.
  have hvarsz2 := wfr_VARS_ZONE_alloc_lval hlval hvarsz1'.
  have hvarss2 := wfr_VARS_STATUS_alloc_lval hlval hvarsz1' hvarss1'.
  have [] := update_tableE (remove_binding_lval table1' r) r oe; last first.
  + move=> ->.
    rewrite /wf_table_vars remove_binding_lval_vars.
    do 2!split=> //.
    by apply wft_VARS_remove_binding_lval.
  move=> [x [e' [?? ->]]]; subst r oe.
  do 2!split=> //.
  apply wft_VARS_table_set_var.
  + by apply hread.
  by apply (wft_VARS_remove_binding_lval hvars1').
Qed.

Local Lemma Wopn xs t o es: Pi_r (Copn xs t o es).
Proof.
  move=> table1 rmap1 table2 rmap2 ii c2 /=.
  case: is_protect_ptr_fail => [[[r ?]?]|].
  + t_xrbindP=> -[{}rmap2 i2] halloc <- <- _.
    move=> [hvars1 hvarsz1 hvarss1].
    rewrite /wf_table_vars remove_binding_lval_vars.
    do 2!split=> //.
    + by apply wft_VARS_remove_binding_lval.
    + by apply (wfr_VARS_ZONE_alloc_protect_ptr halloc).
    by apply (wfr_VARS_STATUS_alloc_protect_ptr halloc).
  case: is_swap_array.
  + t_xrbindP=> -[{}rmap2 i2] halloc <- <- _.
    rewrite /wf_table_vars remove_binding_lvals_vars.
    move=> [*]; do 2!split=> //.
    + by apply wft_VARS_remove_binding_lvals.
    + by apply (wfr_VARS_ZONE_alloc_array_swap halloc).
    by apply (wfr_VARS_STATUS_alloc_array_swap halloc).
  case: is_declassify_array.
  + by t_xrbindP => i ok_i <- <- _ ?; split; first by [].
  t_xrbindP=> {}table2 htable2 _ _ [{}rmap2 xs2] hallocs <- <- _.
  move=> [hvars1 hvarsz1 hvarss1].
  have hvarsz2 := wfr_VARS_ZONE_alloc_lvals hallocs hvarsz1.
  have hvarss2 := wfr_VARS_STATUS_alloc_lvals hallocs hvarsz1 hvarss1.
  have hdefault:
    Ok pp_error_loc (remove_binding_lvals table1 xs) = ok table2 ->
      wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).
  + move=> [<-].
    rewrite /wf_table_vars remove_binding_lvals_vars.
    do 2!split=> //.
    by apply wft_VARS_remove_binding_lvals.
  case: xs hdefault hallocs htable2 => [//|r [|//]] hdefault hallocs.
  case: o hallocs => // o hallocs.
  case: es => [//|e [|//]].
  case: ifP => // _.
  t_xrbindP=> ote hsym.
  case hote: (match ote with | Some _ => _ | _ => _ end) => [table1' oe].
  move=> [<-].
  have [hvars1' hsubset hread]: [/\
    wft_VARS table1',
    Sv.Subset table1.(vars) table1'.(vars) &
    forall e, oe = Some e -> Sv.Subset (read_e e) table1'.(vars)].
  + case: ote hote hsym => [[table e']|] [<- <-] hsym; last by split.
    split.
    + by apply (wft_VARS_symbolic_of_pexpr hsym hvars1).
    + by apply (symbolic_of_pexpr_subset_vars hsym hvars1).
    move=> _ [<-].
    by apply (symbolic_of_pexpr_subset_read hsym hvars1).
  have hvarsz2': wfr_VARS_ZONE table1'.(vars) rmap2.
  + move=> ?? /hvarsz2.
    by apply (subset_vars_wf_vars_zone hsubset).
  have hvarss2': wfr_VARS_STATUS table1'.(vars) rmap2.
  + move=> ??.
    apply (subset_vars_wf_vars_status hsubset).
    by apply hvarss2.
  have [] := update_tableE (remove_binding_lval table1' r) r oe; last first.
  + move=> ->.
    rewrite /wf_table_vars remove_binding_lval_vars.
    do 2!split=> //.
    by apply wft_VARS_remove_binding_lval.
  move=> [x [e' [?? ->]]]; subst r oe.
  do 2!split=> //.
  apply wft_VARS_table_set_var.
  + by apply hread.
  by apply (wft_VARS_remove_binding_lval hvars1').
Qed.

Local Lemma Wsyscall xs o es: Pi_r (Csyscall xs o es).
Proof.
  move=> table1 rmap1 table2 rmap2 ii c2 /=.
  t_xrbindP=> -[{}rmap2 {}c2] halloc [<- <- _].
  move=> [hvars1 hvarsz1 hvarss1].
  rewrite /wf_table_vars remove_binding_lvals_vars.
  do 2!split=> //.
  + by apply wft_VARS_remove_binding_lvals.
  + by apply (wfr_VARS_ZONE_alloc_syscall halloc).
  by apply (wfr_VARS_STATUS_alloc_syscall halloc).
Qed.

(* in practice, vars = Sv.inter var1 vars2, but we don't need it *)
Lemma wfr_VARS_ZONE_merge vars1 vars2 rmap1 rmap2 vars :
  wfr_VARS_ZONE vars1 rmap1 ->
  wfr_VARS_ZONE vars2 rmap2 ->
  wfr_VARS_ZONE (Sv.inter vars1 vars2) (merge vars rmap1 rmap2).
Proof.
  move=> hvarsz1 hvarsz2.
  move=> x sr /=.
  rewrite Mvar.map2P //.
  case hsr1: Mvar.get => [sr1|//].
  case hsr2: Mvar.get => [sr2|//].
  case: eqP => // ? [?]; subst sr1 sr2.
  have := hvarsz1 _ _ hsr1.
  have := hvarsz2 _ _ hsr2.
  by rewrite /wf_vars_zone; clear; SvD.fsetdec.
Qed.

Lemma wf_vars_interval_alt vars i :
  all (fun s => Sv.subset (read_slice s) vars) i ->
  wf_vars_interval vars i.
Proof.
  rewrite /wf_vars_interval.
  elim: i => [|s i ih] /=.
  + move=> _.
    by clear; SvD.fsetdec.
  move=> /andP [/Sv.subset_spec hsubset1 /ih hsubset2].
  by clear -hsubset1 hsubset2; SvD.fsetdec.
Qed.

Lemma wf_vars_status_merge_status vars x status1 status2 :
  wf_vars_status vars (odflt Unknown (merge_status vars x status1 status2)).
Proof.
  case: status1 => [status1|//].
  case: status2 => [status2|//] /=.
  case: status1 status2 => [||i1] [||i2] //=.
  + case: ifP => //= hall.
    apply wf_vars_interval_alt.
    apply: sub_all hall.
    by move=> ? /andP[].
  + case: ifP => //= hall.
    apply wf_vars_interval_alt.
    apply: sub_all hall.
    by move=> ? /andP[].
  case hmerge: merge_interval => [i|//].
  case: ifP => //= hall.
  apply wf_vars_interval_alt.
  apply: sub_all hall.
  by move=> ? /andP[].
Qed.

Lemma wfr_VARS_STATUS_merge vars rmap1 rmap2 :
  wfr_VARS_STATUS vars (merge vars rmap1 rmap2).
Proof.
  move=> r x.
  rewrite /get_var_status /get_status /get_status_map /=.
  rewrite Mr.map2P //.
  case: Mr.get => [sm1|//].
  case: Mr.get => [sm2|//] /=.
  case: ifP => //= _.
  rewrite Mvar.map2P //.
  by apply wf_vars_status_merge_status.
Qed.

Lemma wf_table_vars_merge X table1 rmap1 table2 rmap2 :
  wf_table_vars table1 rmap1 ∧ Sv.Subset X (vars table1) →
  wf_table_vars table2 rmap2 ∧ Sv.Subset X (vars table2) →
  wf_table_vars (merge_table table1 table2) (merge (Sv.inter (vars table1) (vars table2)) rmap1 rmap2)
  ∧ Sv.Subset X (Sv.inter (vars table1) (vars table2)).
Proof.
  move=> [[hvars1' hvarsz1' hvarss1'] hsubset1] [[hvars2  hvarsz2 hvarss2] hsubset2].
  split; last by clear -hsubset1 hsubset2; SvD.fsetdec.
  split=> /=.
  + by apply wft_VARS_merge_table.
  + by apply wfr_VARS_ZONE_merge.
  by apply wfr_VARS_STATUS_merge.
Qed.

Local Lemma Wassert a: Pi_r (Cassert a).
Proof. done. Qed.

Local Lemma Wif e c1 c2: Pc c1 -> Pc c2 -> Pi_r (Cif e c1 c2).
Proof.
  move=> Hc1 Hc2 table1 rmap1 table2 rmap2 ii c /=.
  t_xrbindP=> ? _ [[table1' rmap1']?] /Hc1{}Hc1.
  t_xrbindP=> -[[{}table2 {}rmap2] ?] /Hc2{}Hc2 [<- <- _] /= hvars.
  apply wf_table_vars_merge; auto.
Qed.

Local Lemma Wfor v dir lo hi c: Pc c -> Pi_r (Cfor v (dir,lo,hi) c).
Proof. done. Qed.

Lemma loop2_invariant ii check_c2 n table rmap table' rmap' e' c1' c2':
  (forall table rmap table1 rmap1 table2 rmap2 e' c1' c2',
    check_c2 table rmap = ok ((table1, rmap1), (table2, rmap2), (e', c1', c2')) ->
    wf_table_vars table rmap ->
    (wf_table_vars table1 rmap1 /\ Sv.Subset table.(vars) table1.(vars)) /\
    (wf_table_vars table2 rmap2 /\ Sv.Subset table.(vars) table2.(vars))) ->
  loop2 ii check_c2 n table rmap = ok (table', rmap', (e', c1', c2')) ->
  wf_table_vars table rmap ->
  wf_table_vars table' rmap' /\ Sv.Subset table.(vars) table'.(vars).
Proof.
  move=> hcheck_c2.
  elim: n table rmap => //= n hrec table rmap.
  t_xrbindP=> -[[[table1 rmap1] [table2 rmap2]] [[e1 c11] c12]] hc2.
  move=> + hvarst.
  have [h1 h2] := hcheck_c2 _ _ _ _ _ _ _ _ _ hc2 hvarst.
  case: ifP => _.
  + by move=> [<- <- _ _ _].
  have h : wf_table_vars table rmap /\ Sv.Subset (vars table) (vars table) by split.
  have [hwf hsub]:= wf_table_vars_merge h h2.
  move=> /hrec{} [] // ? /= hsub'; split => //.
  clear -hsub hsub'; SvD.fsetdec.
Qed.

Local Lemma Wwhile a c e ei c': Pc c -> Pc c' -> Pi_r (Cwhile a c e ei c').
Proof.
  move=> Hc Hc' table1 rmap1 table2 rmap2 ii c2 /=.
  t_xrbindP=> -[[{}table2 {}rmap2] [[??]?]] hloop [<- <- _].
  apply: loop2_invariant hloop.
  clear -Hc Hc'.
  move=> table rmap table1 rmap1 table2 rmap2 e' c1' c2'.
  t_xrbindP=> -[[table1' rmap1'] ?] /Hc{}Hc.
  t_xrbindP=> _ _ [[table2' rmap2'] _] /Hc'{}Hc' [<- <- <- <- _ _ _] hvarst1.
  have [hvarst1' hsubset1] := Hc hvarst1.
  have [hvarst2 hsubset2] := Hc' hvarst1'.
  do 2!split=> //.
  by clear -hsubset1 hsubset2; SvD.fsetdec.
Qed.

Local Lemma Wcall xs f es: Pi_r (Ccall xs f es).
Proof.
  move=> table1 rmap1 table2 rmap2 ii c2 /=.
  t_xrbindP=> _ -[{}rmap2 i2] halloc <- <- _.
  move=> [hvars1 hvarsz1 hvarss1].
  move: halloc; rewrite /alloc_call.
  t_xrbindP=> -[rmap1' l] hargs.
  t_xrbindP => -[{}rmap2 ?] hres _ _ _ /= <-.
  have [{}hargs _] := alloc_call_argsE hargs.
  rewrite /wf_table_vars remove_binding_lvals_vars.
  do 2 split=> //.
  + by apply wft_VARS_remove_binding_lvals.
  + have hvarsz1' := wfr_VARS_ZONE_alloc_call_args_aux hargs hvarsz1.
    apply (wfr_VARS_ZONE_alloc_call_res hres) => //.
    by apply (alloc_call_args_aux_wfr_VARS_ZONE_sub_region hargs).
  have hvarss1' := wfr_VARS_STATUS_alloc_call_args_aux hargs hvarsz1 hvarss1.
  by apply (wfr_VARS_STATUS_alloc_call_res hres).
Qed.

Lemma alloc_i_invariant table1 rmap1 i table2 rmap2 c2 :
  alloc_i pmap local_alloc P sao (table1, rmap1) i = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).
Proof.
  exact: (instr_Rect Wmk Wnil Wcons Wasgn Wopn Wsyscall Wassert Wif Wfor Wwhile Wcall).
Qed.

Lemma alloc_is_invariant table1 rmap1 c1 table2 rmap2 c2 :
  fmapM (alloc_i pmap local_alloc P sao) (table1, rmap1) c1 = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wf_table_vars table2 rmap2 /\ Sv.Subset table1.(vars) table2.(vars).
Proof.
  exact: (cmd_rect Wmk Wnil Wcons Wasgn Wopn Wsyscall Wassert Wif Wfor Wwhile Wcall).
Qed.

End SYNTACTIC_INVARIANTS.

(* takes into account the padding due to the alignment of the stack of export functions *)
Definition sf_total_stack e :=
  if is_RAnone e.(sf_return_address) then
    e.(sf_stk_max) + wsize_size e.(sf_align) - 1
  else e.(sf_stk_max).

Definition alloc_ok (SP:sprog) fn m2 :=
  forall fd, get_fundef (p_funcs SP) fn = Some fd ->
  allocatable_stack m2 (sf_total_stack fd.(f_extra)) /\
  (~ is_RAnone fd.(f_extra).(sf_return_address) -> is_align (top_stack m2) fd.(f_extra).(sf_align)).

(* [glob_size] and [rip] were section variables in stack_alloc_proof_1.v, they
   are section variables in this file too. Can we put everything in the same
   section? Probably not if the file is split.
*)
Notation wf_args m1 m2 fn vargs1 vargs2 :=
  (wf_args glob_size rip m1 m2
    (map (omap pp_writable) (local_alloc fn).(sao_params))
    (map (oapp pp_align U8) (local_alloc fn).(sao_params))
    vargs1 vargs2).
Notation wf_results vargs1 vargs2 fn vres1 vres2 :=
  (Forall3 (wf_result vargs1 vargs2) (local_alloc fn).(sao_return) vres1 vres2).
Notation value_eq_or_in_mem_args m fn vargs1 vargs2 :=
  (Forall3 (value_eq_or_in_mem m) (local_alloc fn).(sao_params) vargs1 vargs2).
Notation value_eq_or_in_mem_res m fn vres1 vres2 :=
  (Forall3 (value_eq_or_in_mem m) (local_alloc fn).(sao_return) vres1 vres2).

Definition mem_unchanged_params ms m0 m wptrs vargs1 vargs2 :=
  forall p, validw m0 Aligned p U8 -> ~ validw ms Aligned p U8 ->
  Forall3 (disjoint_from_writable_param p) wptrs vargs1 vargs2 ->
  read m0 Aligned p U8 = read m Aligned p U8.

Notation mem_unchanged_params_fn ms m0 m fn vargs1 vargs2 :=
  (mem_unchanged_params ms m0 m
    (map (omap pp_writable) (local_alloc fn).(sao_params)) vargs1 vargs2).

Lemma wf_table_table_set_var table x e vm vme :
  Sv.Subset (read_e e) table.(vars) ->
  (forall v1,
    get_var true vm x = ok v1 ->
    exists2 v2,
      sem_sexpr vme e = ok v2 & value_uincl v1 v2) ->
  wf_table table vme vm ->
  wf_table (table_set_var table x e) vme vm.
Proof.
  move=> hsub hsem [hvars1 hundef1 hsem1].
  split=> //.
  + move=> y ey /=.
    rewrite Mvar.setP.
    case: eqP => _; last by apply hvars1.
    by move=> [<-].
  move=> y ey vy1 /=.
  rewrite Mvar.setP.
  case: eqP => [<-|_]; last by apply hsem1.
  move=> [<-].
  by apply hsem.
Qed.

(* TODO: write_lvar_ext_eq -> rename into write_lval_ext_eq *)
Lemma wf_table_update_table s1 s2 r e v v' table1 ote table2 oe table3 vme :
  sem_pexpr true gd s1 e = ok v ->
  value_uincl v' v ->
  write_lval true gd r v' s1 = ok s2 ->
  symbolic_of_pexpr (clone fresh_var_ident) table1 e = ok ote ->
  match ote with
  | Some (table, e) => (table, Some e)
  | None => (table1, None)
  end = (table2, oe) ->
  update_table (remove_binding_lval table2 r) r oe = table3 ->
  wf_table table1 vme s1.(evm) ->
  exists vme', [/\
    wf_table table3 vme' s2.(evm),
    vme =[table1.(vars)] vme' &
    Sv.Subset table1.(vars) table3.(vars)].
Proof.
  move=> hv hincl hw hsym hote <- hwft1.
  case: ote hote hsym => [[{}table2 e']|] [<- <-] hsym; last first.
  + move=> /=.
    rewrite remove_binding_lval_vars.
    exists vme; split => //.
    by apply (wf_table_set_lval hw hwft1).
  have [vme' [hwft2 vme_eq hsem]] := wf_table_symbolic_of_pexpr clone_ty hsym hv hwft1.
  have hsubset := symbolic_of_pexpr_subset_vars hsym hwft1.(wft_vars).
  have hsubset' := symbolic_of_pexpr_subset_read hsym hwft1.(wft_vars).
  have hwft2' := wf_table_set_lval hw hwft2.
  exists vme'.
  have [] := update_tableE (remove_binding_lval table2 r) r (Some e');
    last by move=> ->; rewrite remove_binding_lval_vars.
  move=> [x [_ [? [<-] ->]]]; subst r.
  split=> //.
  apply wf_table_table_set_var => //.
  move=> v1.
  move: hw => /= /write_varP [-> _ htr'].
  rewrite /= get_var_eq //; t_xrbindP=> _ <-.
  have [v2 ok_v2 v_uincl] := hsem.
  exists v2 => //.
  apply (value_uincl_trans (vm_truncate_value_uincl htr')).
  by apply (value_uincl_trans hincl v_uincl).
Qed.

Lemma is_swap_arrayP o :
  reflect (exists ws n, o = Opseudo_op (pseudo_operator.Oswap (aarr ws n))) (is_swap_array o).
Proof.
  case: o => /=; try by constructor => -[?[??]].
  case => /=; try by constructor => -[?[??]].
  move=> s; case: is_aarrP => h; constructor.
  + by case: h => [ws [n ->]]; eauto.
  move=> [ws [n []]] heq; apply h; eauto.
Qed.

Lemma subset_vars_wft_DEF vars1 vars2 vme :
  Sv.Subset vars2 vars1 ->
  wft_DEF vars1 vme ->
  wft_DEF vars2 vme.
Proof.
  move=> hsubset hdef1 x x_in; apply hdef1.
  by apply: hsubset x_in.
Qed.

Lemma typecheckP e ty :
  typecheck e = ok ty ->
  forall vme,
    wft_DEF (read_e e) vme ->
    exists2 v, sem_sexpr vme e = ok v & type_of_val v = eval_atype ty.
Proof.
  elim: e ty => [z|x|ws e ih|sg ws e ih|opk e ih|opk e1 ih1 e2 ih2|opk e1 ih1 e2 ih2|opk e1 ih1 e2 ih2] ty /=.
  + move=> [<-] vme _. eexists; first by reflexivity. done.
  + move=> [<-] vme hdef.
    apply hdef.
    rewrite read_e_var.
    by clear; SvD.fsetdec.
  + t_xrbindP=> -[] // hty [<-] vme /(ih _ hty) [v ok_v ty_v].
    rewrite ok_v /=.
    have [z ->] := is_definedI (sem_sexpr_defined ok_v) ty_v.
    rewrite /sem_sop1 /=. eexists; first by reflexivity.
    done.
  + t_xrbindP=> -[] // ws' hty.
    case: ifP => // hcmp.
    move=> [<-] vme /(ih _ hty) [v ok_v ty_v].
    rewrite ok_v /=.
    have [w ->] := is_definedI (sem_sexpr_defined ok_v) ty_v.
    rewrite /sem_sop1 /= truncate_word_le //=.
    eexists; first by reflexivity.
    simpl. done.
  + t_xrbindP=> ty' hty.
    case: ifP => // hsub [<-].
    move=> vme /(ih _ hty) [v ok_v ty_v].
    rewrite ok_v /=.
    case: opk hsub ty_v => [|ws].
    + move=> /subatype_subctype /subctypeEl /= <- ty_v.
      have [z ->] := is_definedI (sem_sexpr_defined ok_v) ty_v.
      rewrite /sem_sop1 /=. eexists; first by reflexivity.
      done.
    move=> /subatype_subctype /subctypeEl /= [ws' [-> hcmp]] ty_v.
    have [w ->] := is_definedI (sem_sexpr_defined ok_v) ty_v.
    rewrite /sem_sop1 /= truncate_word_le //=. eexists; first by reflexivity.
    done.
  + t_xrbindP=> ty1 hty1 ty2 hty2.
    case: ifP => // /andP [hsub1 hsub2].
    move=> [<-] vme hdef.
    have hdef1: wft_DEF (read_e e1) vme.
    + apply: subset_vars_wft_DEF hdef.
      rewrite /read_e /= -/read_e read_eE.
      by clear; SvD.fsetdec.
    have hdef2: wft_DEF (read_e e2) vme.
    + apply: subset_vars_wft_DEF hdef.
      rewrite /read_e /= -/read_e read_eE.
      by clear; SvD.fsetdec.
    have [v1 ok_v1 ty_v1] := ih1 _ hty1 _ hdef1.
    have [v2 ok_v2 ty_v2] := ih2 _ hty2 _ hdef2.
    rewrite ok_v1 ok_v2 /=.
    case: opk hsub1 hsub2 ty_v1 ty_v2 {hdef} => [|ws].
    + move=> /subatype_subctype /subctypeEl <- /subatype_subctype /subctypeEl <- /= ty_v1 ty_v2.
      have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
      have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
      rewrite /sem_sop2 /=.
      eexists; first by reflexivity. done.
    move=> /subatype_subctype /subctypeEl [ws1 [-> hcmp1]] /subatype_subctype /subctypeEl [ws2 [-> hcmp2]] ty_v1 ty_v2.
    have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
    have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
    rewrite /sem_sop2 /= !truncate_word_le //=.
    eexists; first by reflexivity.
    done.
  + t_xrbindP=> ty1 hty1 ty2 hty2.
    case: ifP => // /andP [hsub1 hsub2].
    move=> [<-] vme hdef.
    have hdef1: wft_DEF (read_e e1) vme.
    + apply: subset_vars_wft_DEF hdef.
      rewrite /read_e /= -/read_e read_eE.
      by clear; SvD.fsetdec.
    have hdef2: wft_DEF (read_e e2) vme.
    + apply: subset_vars_wft_DEF hdef.
      rewrite /read_e /= -/read_e read_eE.
      by clear; SvD.fsetdec.
    have [v1 ok_v1 ty_v1] := ih1 _ hty1 _ hdef1.
    have [v2 ok_v2 ty_v2] := ih2 _ hty2 _ hdef2.
    rewrite ok_v1 ok_v2 /=.
    case: opk hsub1 hsub2 ty_v1 ty_v2 {hdef} => [|ws].
    + move=> /subatype_subctype /subctypeEl <- /subatype_subctype /subctypeEl <- /= ty_v1 ty_v2.
      have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
      have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
      rewrite /sem_sop2 /=.
      eexists; first by reflexivity. done.
    move=> /subatype_subctype /subctypeEl [ws1 [-> hcmp1]] /subatype_subctype /subctypeEl [ws2 [-> hcmp2]] ty_v1 ty_v2.
    have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
    have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
    rewrite /sem_sop2 /= !truncate_word_le //=.
    eexists; first by reflexivity.
    done.
  t_xrbindP=> ty1 hty1 ty2 hty2.
  case: ifP => // /andP [hsub1 hsub2].
  move=> [<-] vme hdef.
  have hdef1: wft_DEF (read_e e1) vme.
  + apply: subset_vars_wft_DEF hdef.
    rewrite /read_e /= -/read_e read_eE.
    by clear; SvD.fsetdec.
  have hdef2: wft_DEF (read_e e2) vme.
  + apply: subset_vars_wft_DEF hdef.
    rewrite /read_e /= -/read_e read_eE.
    by clear; SvD.fsetdec.
  have [v1 ok_v1 ty_v1] := ih1 _ hty1 _ hdef1.
  have [v2 ok_v2 ty_v2] := ih2 _ hty2 _ hdef2.
  rewrite ok_v1 ok_v2 /=.
  case: opk hsub1 hsub2 ty_v1 ty_v2 {hdef} => [|ws].
  + move=> /subatype_subctype /subctypeEl <- /subatype_subctype /subctypeEl <- /= ty_v1 ty_v2.
    have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
    have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
    rewrite /sem_sop2 /=.
    eexists; first by reflexivity. done.
  move=> /subatype_subctype /subctypeEl [ws1 [-> hcmp1]] /subatype_subctype /subctypeEl [ws2 [-> hcmp2]] ty_v1 ty_v2.
  have [z1 ->] := is_definedI (sem_sexpr_defined ok_v1) ty_v1.
  have [z2 ->] := is_definedI (sem_sexpr_defined ok_v2) ty_v2.
  rewrite /sem_sop2 /= !truncate_word_le //=.
  eexists; first by reflexivity.
  done.
Qed.

Lemma typecheck_sliceP s :
  typecheck_slice s ->
  forall vme,
    wft_DEF (read_slice s) vme ->
    exists cs, sem_slice vme s = ok cs.
Proof.
  rewrite /typecheck_slice.
  case ofs_ty: typecheck => [[]|] //.
  case len_ty: typecheck => [[]|] // _.
  move=> vme hdef.
  have ofs_def: wft_DEF (read_e s.(ss_ofs)) vme.
  + apply: subset_vars_wft_DEF hdef.
    rewrite /read_slice. clear; SvD.fsetdec.
  have len_def: wft_DEF (read_e s.(ss_len)) vme.
  + apply: subset_vars_wft_DEF hdef.
    rewrite /read_slice. clear; SvD.fsetdec.
  have [vofs ok_vofs vofs_ty] := typecheckP ofs_ty ofs_def.
  have [ofsi ?] := is_definedI (sem_sexpr_defined ok_vofs) vofs_ty; subst vofs.
  have [vlen ok_vlen vlen_ty] := typecheckP len_ty len_def.
  have [leni ?] := is_definedI (sem_sexpr_defined ok_vlen) vlen_ty; subst vlen.
  rewrite /sem_slice ok_vofs ok_vlen /=.
  by eexists; reflexivity.
Qed.

Lemma typecheck_intervalP vme i :
  all typecheck_slice i ->
  wft_DEF (read_interval i) vme ->
  wf_interval vme i.
Proof.
  rewrite /wf_interval.
  elim: i => [|s i ih] /=.
  + move=> _ _.
    by exists [::].
  move=> /andP [hty1 hty2] hdef.
  have hdef1: wft_DEF (read_slice s) vme.
  + apply: subset_vars_wft_DEF hdef.
    by clear; SvD.fsetdec.
  have hdef2: wft_DEF (read_interval i) vme.
  + apply: subset_vars_wft_DEF hdef.
    by clear; SvD.fsetdec.
  have [cs ok_cs] := typecheck_sliceP hty1 hdef1.
  have [ci ok_ci] := ih hty2 hdef2.
  rewrite ok_cs ok_ci /=.
  by eexists; reflexivity.
Qed.

Lemma wf_status_merge_status vars vme x status1 status2 :
  wft_DEF vars vme ->
  wf_status vme (odflt Unknown (merge_status vars x status1 status2)).
Proof.
  move=> hdef.
  case: status1 => [status1|//].
  case: status2 => [status2|//] /=.
  case: status1 status2 => [||i1] [||i2] //=.
  + case: ifP => //= hall.
    apply typecheck_intervalP.
    + apply: sub_all hall.
      by move=> ? /andP[].
    apply: subset_vars_wft_DEF hdef.
    apply wf_vars_interval_alt.
    apply: sub_all hall.
    by move=> ? /andP[].
  + case: ifP => //= hall.
    apply typecheck_intervalP.
    + apply: sub_all hall.
      by move=> ? /andP[].
    apply: subset_vars_wft_DEF hdef.
    apply wf_vars_interval_alt.
    apply: sub_all hall.
    by move=> ? /andP[].
  case hmerge: merge_interval => [i|//].
  case: ifP => //= hall.
  apply typecheck_intervalP.
  + apply: sub_all hall.
    by move=> ? /andP[].
  apply: subset_vars_wft_DEF hdef.
  apply wf_vars_interval_alt.
  apply: sub_all hall.
  by move=> ? /andP[].
Qed.

Lemma wfr_STATUS_merge vars vme rmap1 rmap2 :
  wft_DEF vars vme ->
  wfr_STATUS (merge vars rmap1 rmap2) vme.
Proof.
  move=> hdef r x.
  rewrite /get_var_status /get_status /get_status_map /=.
  rewrite Mr.map2P //.
  case: Mr.get => [sm1|//].
  case: Mr.get => [sm2|//] /=.
  case: ifP => //= _.
  rewrite Mvar.map2P //.
  by apply wf_status_merge_status.
Qed.

Lemma incl_table_refl : Reflexive incl_table.
Proof.
  move=> table.
  apply /and3P; split.
  + apply /Mvar.inclP => x.
    by case: Mvar.get.
  + apply /Uint63.lebP.
    by clear; lia.
  by apply /Sv.subset_spec.
Qed.

Lemma incl_table_trans : Transitive incl_table.
Proof.
  move=> table1 table2 table3 /and3P [hincl1 hle1 hsubset1] /and3P [hincl2 hle2 hsubset2].
  apply /and3P; split.
  + apply /Mvar.inclP => x.
    have /Mvar.inclP /(_ x) := hincl2.
    have /Mvar.inclP /(_ x) := hincl1.
    case: Mvar.get => [e1|//].
    case: Mvar.get => [e2|//].
    by move=> /eqP <-.
  + apply /Uint63.lebP.
    have /Uint63.lebP := hle1.
    have /Uint63.lebP := hle2.
    by clear; lia.
  apply /Sv.subset_spec.
  move/Sv.subset_spec : hsubset1.
  move/Sv.subset_spec : hsubset2.
  by clear; SvD.fsetdec.
Qed.

(* We have property
     [forall vme, wft_DEF table1.(vars) vme -> wfr_STATUS rmap1 vme]
   as soon as we call merge.
   But we can also return directly if the inclusion tests succeed. In this case,
   we know that the results are equal to the inputs.
   The two cases are expressed with a disjunction. *)
Lemma loop2P ii check_c2 n table rmap table' rmap' e' c1' c2' :
  (forall table rmap table1 rmap1 table2 rmap2 e' c1' c2',
    check_c2 table rmap = ok ((table1, rmap1), (table2, rmap2), (e', c1', c2')) ->
    wf_table_vars table rmap ->
    (wf_table_vars table1 rmap1 /\ Sv.Subset table.(vars) table1.(vars)) /\
    (wf_table_vars table2 rmap2 /\ Sv.Subset table.(vars) table2.(vars))) ->
  loop2 ii check_c2 n table rmap = ok (table', rmap', (e', c1', c2')) ->
  wf_table_vars table rmap ->
  exists table1 rmap1 table2 rmap2, [/\
    incl_table table1 table, wf_table_vars table1 rmap1 /\ Sv.Subset table.(vars) table1.(vars),
    Incl rmap1 rmap, rmap1 = rmap /\ table1 = table \/ (forall vme, wft_DEF table1.(vars) vme -> wfr_STATUS rmap1 vme),
    check_c2 table1 rmap1 = ok ((table', rmap'), (table2, rmap2), (e', c1', c2')),
    incl_table table1 table2 &
    incl rmap1 rmap2].
Proof.
  move=> hcheck_c2.
  elim: n table rmap => //= n hrec table rmap.
  t_xrbindP=> -[[[table1 rmap1] [table2 rmap2]] [[e1 c11] c12]] hc2.
  move=> + hvarst.
  have [h1 h2] :=
    hcheck_c2 _ _ _ _ _ _ _ _ _ hc2 hvarst.
  case: ifP.
  + move=> /andP [hincl1 hincl2] [<- <- <- <- <-].
    exists table, rmap, table2, rmap2; split=> //.
    + by apply incl_table_refl.
    + by split.
    + by apply Incl_refl.
    by left.
  have h : wf_table_vars table rmap /\ Sv.Subset (vars table) (vars table) by split.
  have [hwf hsub]:= wf_table_vars_merge h h2.
  move=> _ /hrec{} [] //.
  move=> table3 [rmap3 [table4 [rmap4 []]]] hinclt3 [hvarst3 hsubset3] hinclr3 hdef3 {}hc2 hinclt4 hinclr4.
  exists table3, rmap3, table4, rmap4; split=> //.
  + by apply (incl_table_trans hinclt3); apply incl_table_merge_table_l.
  + split => //.
    move: hsub hsubset3 => /=.
    by clear; SvD.fsetdec.
  + by apply (Incl_trans hinclr3); apply incl_Incl; apply incl_merge_l.
  right.
  case: hdef3 => // -[-> ->] vme.
  by apply wfr_STATUS_merge.
Qed.

Lemma sao_frame_size_ge0 sao :
  (0 <= sao.(sao_size))%Z ->
  (0 <= sao.(sao_extra_size))%Z ->
  (0 <= sao_frame_size sao)%Z.
Proof.
  move=> hsz hextra.
  rewrite /sao_frame_size.
  case: is_RAnone; first by clear -hsz hextra; lia.
  have := round_ws_range (sao_align sao) (sao_size sao + sao_extra_size sao).
  by clear -hsz hextra; lia.
Qed.

Lemma alloc_fd_max_size_ge0 pex fn fd fd' :
  alloc_fd pex mglob local_alloc fn fd = ok fd' ->
  0 <= (local_alloc fn).(sao_max_size).
Proof.
  rewrite /alloc_fd /alloc_fd_aux /=.
  t_xrbindP=> ?? hlayout [[??]?] hlocal_map.
  t_xrbindP=> -[[[??]?]?] hparams.
  t_xrbindP=> /ZleP hextra /ZleP hmax _ _ _ _.
  have hsize := init_stack_layout_size_ge0 hlayout.
  apply: Z.le_trans hmax.
  by apply sao_frame_size_ge0.
Qed.

Lemma sub_region_cleared_sub_region_at_ofs Slots Writable Align vme rmap sr ty ofs ofsi ty2 :
  wf_sub_region Slots Writable Align vme sr ty ->
  sem_sexpr vme ofs >>= to_int = ok ofsi ->
  0 <= ofsi /\ ofsi + csize_of ty2 <= csize_of ty ->
  sub_region_cleared rmap vme sr ->
  sub_region_cleared rmap vme (sub_region_at_ofs sr ofs (Sconst (csize_of ty2))).
Proof.
  move=> hwf ok_ofsi hofsi hcleared.
  have [cs ok_cs wf_cs] := hwf.(wfsr_zone).
  have [cs' [ok_cs' _ hsub]] := sub_zone_at_ofsP ok_cs wf_cs ok_ofsi hofsi.
  move=> x off /hcleared [srx [hsrx hdisj]].
  exists srx; split=> //=.
  rewrite ok_cs'.
  move=> _ csx [<-] ok_csx hoff.
  move=> /(zbetween_concrete_sliceP (sub_concrete_slice_incl hsub)).
  by apply hdisj.
Qed.

(* Actually, I think we could have proved something only for arrays, since we
   use this result when the target value is a pointer, in which case the source
   value is an array. But it is not clear whether we know that the source value
   is an array at the point where we need this lemma. And now that we have this
   more general version...
*)
Lemma value_uincl_get_val_byte v1 v2 :
  value_uincl v1 v2 ->
  forall off w,
    get_val_byte v1 off = ok w ->
    get_val_byte v2 off = ok w.
Proof.
  clear.
  move=> /value_uinclE; case: v1 => //= >.
  + by move=> [? -> H] > /=; case: H => _; apply.
  move=> [? [? [-> H]]] >.
  case: ifP => //=; rewrite !zify; move: H => /andP[hle /eqP ->] hoff.
  have hle' := Z.divide_pos_le _ _ (wsize_size_pos _) (wsize_size_le hle).
  move=> <-; rewrite ifT; last by rewrite !zify; lia.
  by f_equal; symmetry; apply zero_extend_wread8.
Qed.

(* We don't need the hypothesis that [varg1] and [varg1'] are arrays, since
   we have the powerful [value_uincl_get_val_byte]. If we had a weaker version,
   we should probably add this hypothesis.
*)
(* This lemma applies both to params and results. *)
Lemma mapM2_truncate_val_value_eq_or_in_mem {A} tys vargs1 vargs1' m2 (l:seq (option A)) vargs2 :
  mapM2 ErrType dc_truncate_val (map eval_atype tys) vargs1 = ok vargs1' ->
  Forall3 (value_eq_or_in_mem m2) l vargs1 vargs2 ->
  exists vargs2',
    mapM2 ErrType dc_truncate_val
      (map eval_atype
        (map2 (fun o ty =>
          match o with
          | Some _ => spointer
          | None => ty
          end) l tys)) vargs2 = ok vargs2' /\
    Forall3 (value_eq_or_in_mem m2) l vargs1' vargs2'.
Proof.
  move=> htr heqinmems.
  elim: {l vargs1 vargs2} heqinmems tys vargs1' htr.
  + move=> [|//] _ /= [<-].
    eexists; split; first by reflexivity.
    by constructor.
  move=> oa varg1 varg2 vargs1 vargs2 l heqinmem _ ih [//|ty tys] /=.
  t_xrbindP=> _ varg1' hvarg1' vargs1' /ih{ih}[vargs2' [htr' heqinmems']] <-.
  rewrite htr' /=.
  case: oa heqinmem => [a|] /=.
  + move=> [p [-> hread]].
    have -> /=: dc_truncate_val (cword Uptr) (Vword p) = ok (Vword p).
    + rewrite /dc_truncate_val.
      case: ifP => //.
      by rewrite /truncate_val /= truncate_word_u.
    eexists; split; first by reflexivity.
    constructor=> //.
    exists p; split=> //.
    move=> off w hget; apply hread.
    apply: value_uincl_get_val_byte hget.
    by apply (dc_truncate_value_uincl hvarg1').
  move=> ->.
  rewrite hvarg1' /=.
  eexists; split; first by reflexivity.
  by constructor.
Qed.

Lemma mapM2_truncate_val_wf_args tyin vargs1 vargs1' vargs2 vargs2' m1 m2 fn :
  mapM2 ErrType dc_truncate_val (map eval_atype tyin) vargs1 = ok vargs1' ->
  mapM2 ErrType dc_truncate_val
    (map eval_atype
      (map2 (fun o ty =>
        match o with
        | Some _ => spointer
        | None => ty
        end) (sao_params (local_alloc fn)) tyin)) vargs2 = ok vargs2' ->
  wf_args m1 m2 fn vargs1 vargs2 ->
  wf_args m1 m2 fn vargs1' vargs2'.
Proof.
  move=> htr1 htr2 hargs.
  move=> i; move: (hargs i); rewrite /wf_arg.
  case ok_w: nth => [writable|//].
  have := nth_not_default ok_w ltac:(discriminate); rewrite size_map => hi.
  have := size_mapM2 htr1; rewrite size_map => -[hsize1 hsize1'].
  have := size_mapM2 htr2; rewrite map2E !size_map size_zip => -[hsize2 hsize2'].
  move=> [p [hp hargp]].
  have hi2 := nth_not_default hp ltac:(discriminate).
  exists p; split.
  + have := mapM2_nth htr2 cbool (Vbool true) (Vbool true).
    rewrite map2E !size_map size_zip hsize2 => /(_ _ hi2).
    rewrite (nth_map abool); last by rewrite size_map size_zip hsize2.
    rewrite (nth_map (None, abool)); last by rewrite size_zip hsize2.
    rewrite nth_zip_cond size_zip hsize2 hi2 /=.
    move: ok_w; rewrite (nth_map None) //; apply: obindP=> _ -> _.
    rewrite hp.
    rewrite /dc_truncate_val.
    case: ifP.
    + by move=> _ [<-].
    by rewrite /truncate_val /= truncate_word_u => _ [<-].
  case: hargp => halign hover hvalid hfresh hwnglob hdisj.
  have hle:
    size_val (nth (Vbool true) vargs1' i) <= size_val (nth (Vbool true) vargs1 i).
  + have hi1': (i < size vargs1')%nat.
    + rewrite -hsize1'; apply (leq_trans hi2).
      by rewrite -hsize2; apply geq_minr.
    have hincl :=
      Forall2_nth (mapM2_dc_truncate_value_uincl htr1)
        (Vbool true) (Vbool true) hi1'.
    by apply (csize_of_le (value_uincl_subctype hincl)).
  split=> //.
  + move=> hpos.
    apply halign.
    by clear -hle hpos; lia.
  + by apply (no_overflow_incl (zbetween_le _ hle)).
  + move=> w hb; apply hvalid.
    apply: zbetween_trans hb.
    by apply zbetween_le.
  + move=> w + hpos _.
    have {}hpos: 0 < size_val (nth (Vbool true) vargs1 i).
    + by clear -hle hpos; lia.
    move=> /hfresh /(_ hpos erefl).
    apply disjoint_zrange_incl_l.
    by apply zbetween_le.
  + move=> hw hgsize hpos.
    have {}hpos: 0 < size_val (nth (Vbool true) vargs1 i).
    + by clear -hle hpos; lia.
    apply: disjoint_zrange_incl_r (hwnglob hw hgsize hpos).
    by apply zbetween_le.
  move=> hw j vaj pj neq_ij ok_writablej ok_vaj ok_pj hposi hposj.
  have hj2' := nth_not_default ok_pj ltac:(discriminate).
  apply (disjoint_zrange_incl_l (zbetween_le _ hle)).
  have hle':
    size_val (nth (Vbool true) vargs1' j) <= size_val (nth (Vbool true) vargs1 j).
  + have hj1': (j < size vargs1')%nat.
    + rewrite -hsize1'; apply (leq_trans hj2').
      by rewrite -hsize2'; apply geq_minr.
    have hincl :=
      Forall2_nth (mapM2_dc_truncate_value_uincl htr1)
        (Vbool true) (Vbool true) hj1'.
    by apply (csize_of_le (value_uincl_subctype hincl)).
  rewrite -ok_vaj.
  apply (disjoint_zrange_incl_r (zbetween_le _ hle')).
  have {}hposi : 0 < size_val (nth (Vbool true) vargs1 i).
  + by clear -hle hposi; lia.
  have {}hposj : 0 < size_val (nth (Vbool true) vargs1 j).
  + by rewrite ok_vaj in hle'; clear -hle' hposj; lia.
  apply (hdisj hw j) => //.
  move /isSomeP: ok_writablej => [writablej ok_writablej].
  have := nth_not_default ok_writablej ltac:(discriminate); rewrite size_map => hj.
  move: (hargs j); rewrite /wf_arg ok_writablej => -[pj' [ok_pj' _]].
  have := mapM2_nth htr2 cbool (Vbool true) (Vbool true).
  rewrite map2E !size_map size_zip hsize2' => /(_ _ hj2').
  rewrite (nth_map abool); last by rewrite size_map size_zip hsize2'.
  rewrite (nth_map (None, abool)); last by rewrite size_zip hsize2'.
  rewrite nth_zip_cond size_zip hsize2' hj2' /=.
  move: ok_writablej; rewrite (nth_map None) //; apply: obindP=> _ -> _.
  rewrite ok_pj ok_pj'.
  rewrite /dc_truncate_val.
  case: ifP.
  + by move=> _ [<-].
  by rewrite /truncate_val /= truncate_word_u => _ [<-].
Qed.

(* If the parameter is a reg ptr, [varg2] is a pointer, and is equal to [varg2']. *)
Lemma mapM2_truncate_val_ptr_eq m fn vargs1 vargs2 :
  value_eq_or_in_mem_args m fn vargs1 vargs2 ->
  forall tyin vargs2',
  mapM2 ErrType dc_truncate_val
    (map eval_atype
      (map2 (fun o ty =>
            match o with
            | Some _ => spointer
            | None => ty
            end) (sao_params (local_alloc fn)) tyin)) vargs2 = ok vargs2' ->
  Forall3 (fun opi varg varg' => opi <> None -> varg = varg') (local_alloc fn).(sao_params) vargs2 vargs2'.
Proof.
  elim {vargs1 vargs2}.
  + by move=> _ _ [<-]; constructor.
  move=> opi varg1 varg2 sao_params vargs1 vargs2 heqinmem _ ih [//|ty tyin] /=.
  t_xrbindP=> _ varg2' hvarg2' vargs2' /ih{}ih <-.
  constructor=> //.
  case: opi heqinmem hvarg2' => [pi|//] [p [-> _]].
  rewrite /dc_truncate_val; case:ifP => [_ [] //| _].
  rewrite /truncate_val /= truncate_word_u.
  by move=> [<-].
Qed.

Lemma mapM2_truncate_val_wf_results tyout vres1 vres1' vres2 vres2' m fn vargs1 vargs2 :
  mapM2 ErrType dc_truncate_val (map eval_atype tyout) vres1 = ok vres1' ->
  mapM2 ErrType dc_truncate_val
    (map eval_atype
      (map2 (fun o ty =>
        match o with
        | Some _ => spointer
        | None => ty
        end) (sao_return (local_alloc fn)) tyout)) vres2 = ok vres2' ->
  value_eq_or_in_mem_res m fn vres1 vres2 ->
  wf_results vargs1 vargs2 fn vres1 vres2 ->
  wf_results vargs1 vargs2 fn vres1' vres2'.
Proof.
  move=> htr1 htr2 heqinmems hresults.
  elim: {vres1 vres2} hresults heqinmems tyout vres1' vres2' htr1 htr2.
  + by move=> _ [|//] _ _ /= [<-] [<-]; constructor.
  move=> oi vr1 vr2 sao_returns vres1 vres2 hresult _ ih /List_Forall3_inv /=
    [heqinmem /ih{}ih] [//|ty tyout] /=.
  t_xrbindP=> ?? vr1' hvr1' vres1' /ih{}ih <- vr2' hvr2' vres2' /ih{}ih <-.
  constructor=> //.
  case: oi heqinmem hresult hvr2' => [i|//] /= [p [-> _]] hresultp.
  have ->: dc_truncate_val (cword Uptr) (Vword p) = ok (Vword p).
  + rewrite /dc_truncate_val; case: ifP => // _.
    by rewrite /truncate_val /= truncate_word_u.
  move=> [<-].
  case: hresultp => hsub hargs.
  split=> //.
  apply: subctype_trans hsub.
  by apply (value_uincl_subctype (dc_truncate_value_uincl hvr1')).
Qed.

Hypothesis rip_rsp_neq : P'.(p_extra).(sp_rip) <> P'.(p_extra).(sp_rsp).

(* could probably be written
   Forall2 (fun x v2 => is_aarr x.(vtype) -> size_slot x <= size_val v) l params
   But maybe more complex to use?
*)
Lemma write_vars_subtype A (l:seq (option A)) params :
  List.Forall2 (fun o (x:var_i) => o <> None -> is_aarr x.(vtype)) l params ->
  forall wdb vargs1 s1 s2,
  write_vars wdb params vargs1 s1 = ok s2 ->
  Forall3 (fun o (x:var_i) v => o <> None -> subctype (eval_atype x.(vtype)) (type_of_val v)) l params vargs1.
Proof.
  elim {l params}.
  + by move=> ? [|//] _ _ _; constructor.
  move=> o x l params harr _ ih wdb [//|varg1 vargs1] /=.
  t_xrbindP=> s1 s3 s2 hw /ih{}ih.
  constructor=> //.
  move=> /harr /is_aarrP [ws [n hty]].
  move/write_varP: hw => [_ _];rewrite hty => /vm_truncate_valEl [> ->] //.
Qed.

Lemma valid_incl_wf_args m1 m2 m3 fn vargs1 vargs2 :
  (forall p, validw m2 Aligned p U8 -> validw m3 Aligned p U8) ->
  wf_args m1 m2 fn vargs1 vargs2 ->
  wf_args m1 m3 fn vargs1 vargs2.
Proof.
  move=> hincl hargs.
  move=> i; move: (hargs i); rewrite /wf_arg.
  case ok_w: nth => [writable|//].
  move=> [p [hp hargp]].
  exists p; split=> //.
  case: hargp => halign hover hvalid hfresh hwnglob hdisj.
  split=> //.
  by move=> w hb; apply (hincl _ (hvalid _ hb)).
Qed.

Corollary alloc_stack_spec_wf_args m1 m2 fn vargs1 vargs2 ws sz ioff sz' m3 :
  wf_args m1 m2 fn vargs1 vargs2 ->
  alloc_stack_spec m2 ws sz ioff sz' m3 ->
  wf_args m1 m3 fn vargs1 vargs2.
Proof.
  move=> hargs hass.
  apply: valid_incl_wf_args hargs.
  by move=> p hp; rewrite hass.(ass_valid) hp.
Qed.

Lemma read_incl_value_eq_or_in_mem {A} m1 m2 (l:seq (option A)) vs1 vs2 :
  (forall p w, read m1 Aligned p U8 = ok w -> read m2 Aligned p U8 = ok w) ->
  Forall3 (value_eq_or_in_mem m1) l vs1 vs2 ->
  Forall3 (value_eq_or_in_mem m2) l vs1 vs2.
Proof.
  move=> hincl.
  apply Forall3_impl.
  move=> [writable|//] /= v1 v2.
  move=> [p [-> hread]].
  eexists; split; first by reflexivity.
  by move=> off w /hread; apply hincl.
Qed.

Corollary alloc_stack_spec_value_eq_or_in_mem m2 fn vargs1 vargs2 ws sz ioff sz' m3 :
  value_eq_or_in_mem_args m2 fn vargs1 vargs2 ->
  alloc_stack_spec m2 ws sz ioff sz' m3 ->
  value_eq_or_in_mem_args m3 fn vargs1 vargs2.
Proof.
  move=> heqinmem hass.
  apply: read_incl_value_eq_or_in_mem heqinmem.
  by move=> p w ok_w; rewrite -(hass.(ass_read_old8) (readV ok_w)).
Qed.

Lemma alloc_stack_spec_extend_mem m1 m2 ws sz ioff sz' m3 :
  extend_mem m1 m2 rip global_data ->
  alloc_stack_spec m2 ws sz ioff sz' m3 ->
  extend_mem m1 m3 rip global_data.
Proof.
  move=> hext hass.
  case:(hext) => hover halign hold hfresh hvalid hnew.
  split=> //.
  + move=> ??; rewrite hold //.
    apply hass.(ass_read_old8).
    by apply hvalid; apply /orP; left.
  + move=> ? /hvalid.
    by rewrite hass.(ass_valid) => ->.
  move=> i hi; rewrite -hnew //.
  symmetry.
  apply hass.(ass_read_old8).
  apply hvalid; apply /orP; right.
  apply: between_byte hi => //.
  by apply zbetween_refl.
Qed.

Lemma free_stack_spec_extend_mem m1 m2 m3 :
  extend_mem m1 m2 rip global_data ->
  free_stack_spec m2 m3 ->
  (forall p, validw m1 Aligned p U8 || between rip (Z.of_nat (size global_data)) p U8 -> validw m3 Aligned p U8) ->
  extend_mem m1 m3 rip global_data.
Proof.
  move=> hext hfss hincl.
  case:(hext) => hover halign hold hfresh hvalid hnew.
  split=> //.
  + move=> p ?.
    rewrite -hfss.(fss_read_old8); first by apply hold.
    apply hincl.
    by apply /orP; left.
  move=> i hi.
  rewrite -hfss.(fss_read_old8); first by apply hnew.
  apply hincl.
  apply /orP; right.
  apply: between_byte hi => //.
  by apply zbetween_refl.
Qed.

Lemma value_uincl_wf_results fn vargs1 vargs2 vargs1' vargs2' vres1 vres2 :
  size vargs1 = size (local_alloc fn).(sao_params) ->
  values_uincl vargs1' vargs1 ->
  Forall3 (fun opi varg varg' => opi <> None -> varg = varg') (local_alloc fn).(sao_params) vargs2 vargs2' ->
  List.Forall (fun oi => forall i, oi = Some i -> nth None (local_alloc fn).(sao_params) i <> None) (local_alloc fn).(sao_return) ->
  wf_results vargs1' vargs2' fn vres1 vres2 ->
  wf_results vargs1 vargs2 fn vres1 vres2.
Proof.
  move=> hsize hincl hptreq hnnone.
  apply Forall3_impl_in.
  move=> [i|//] /= vr1 vr2 hini _ _ hresultp.
  have /List.Forall_forall -/(_ _ hini _ refl_equal) := hnnone.
  case hpi: nth => [pi|//] _.
  have hi := nth_not_default hpi ltac:(discriminate).
  case: hresultp => hsub hargs.
  split; last first.
  + by rewrite (Forall3_nth hptreq None (Vbool true) (Vbool true)
      hi ltac:(congruence)).
  have := Forall2_nth hincl (Vbool true) (Vbool true).
  rewrite (Forall2_size hincl) hsize => /(_ _ hi) /value_uincl_subctype.
  by apply subctype_trans.
Qed.

Lemma free_stack_spec_value_eq_or_in_mem m1 m2 m3 m3' fn vargs1 vargs2 vres1 vres2 :
  wf_args m1 m3 fn vargs1 vargs2 ->
  validw m3 =3 validw m3' ->
  free_stack_spec m2 m3' ->
  List.Forall (fun oi => forall i, oi = Some i -> nth None (local_alloc fn).(sao_params) i <> None) (local_alloc fn).(sao_return) ->
  wf_results vargs1 vargs2 fn vres1 vres2 ->
  value_eq_or_in_mem_res m2 fn vres1 vres2 ->
  value_eq_or_in_mem_res m3' fn vres1 vres2.
Proof.
  move=> hargs hvalideq hfss hforall hresults heqinmems.
  have [hsize1 hsize2] := Forall3_size heqinmems.
  apply (nth_Forall3 None (Vbool true) (Vbool true) hsize1 hsize2) => i hi.
  have := Forall3_nth hresults None (Vbool true) (Vbool true) hi.
  have := Forall3_nth heqinmems None (Vbool true) (Vbool true) hi.
  have := Forall_nth hforall None hi.
  case: nth => [j|//].
  move=> /(_ _ erefl).
  case hpi: nth => [pi|//] _.
  have hj := nth_not_default hpi ltac:(discriminate).
  move=> /= [p [-> hread]] hresultp.
  exists p; split; first by reflexivity.
  move=> off w /[dup] /get_val_byte_bound hoff.
  rewrite -hfss.(fss_read_old8); first by apply hread.
  move: (hargs j); rewrite /wf_arg (nth_map None) //.
  rewrite hpi /= -hresultp.(wrp_args).
  move=> [_ [[<-] hargp]].
  rewrite -hvalideq.
  apply hargp.(wap_valid).
  have hsub := hresultp.(wrp_subctype).
  apply: between_byte hoff.
  + by apply (no_overflow_incl (zbetween_le _ (csize_of_le hsub)) hargp.(wap_no_overflow)).
  by apply: zbetween_le (csize_of_le hsub).
Qed.

Lemma value_uincl_disjoint_from_writable_params fn vargs1 vargs1' vargs2 vargs2' p :
  values_uincl vargs1' vargs1 ->
  Forall3 (fun opi varg varg' => opi <> None -> varg = varg') (local_alloc fn).(sao_params) vargs2 vargs2' ->
  Forall3 (disjoint_from_writable_param p)
    (map (omap pp_writable) (local_alloc fn).(sao_params)) vargs1 vargs2 ->
  Forall3 (disjoint_from_writable_param p)
    (map (omap pp_writable) (local_alloc fn).(sao_params)) vargs1' vargs2'.
Proof.
  move=> hincl hptreq hdisj.
  elim: {vargs2 vargs2'} hptreq vargs1 hdisj vargs1' hincl.
  + move=> [|??] /List_Forall3_inv //= _ _ /List_Forall2_inv_r ->.
    by constructor.
  move=> opi varg2 varg2' sao_params vargs2 vargs2' hptreq _ ih.
  move=> [|varg1 vargs1] /List_Forall3_inv //= [hdisj /ih{}ih].
  move=> _ /List_Forall2_inv_r [varg1' [vargs1' [-> [hincl /ih{}ih]]]].
  constructor=> //.
  move=> p2; apply: obindP => pi ? [hw] ?; subst opi varg2'.
  move=> hpos _.
  have {}hpos: 0 < size_val varg1.
  + by have := csize_of_le (value_uincl_subctype hincl); clear -hpos; lia.
  apply (disjoint_zrange_incl_l (zbetween_le _ (csize_of_le (value_uincl_subctype hincl)))).
  apply: hdisj hpos erefl.
  + by rewrite /= hw.
  by apply hptreq.
Qed.

Section SEM.

Let ePi_r s1 (i1:instr_r) s2 :=
  forall pmap rsp Slots Addr Writable Align table1 rmap1 table2 rmap2 ii1 c2,
  wf_pmap pmap rsp rip Slots Addr Writable Align ->
  wf_Slots Slots Addr Writable Align ->
  forall sao,
  alloc_i pmap local_alloc P sao (table1, rmap1) (MkI ii1 i1) = ok (table2, rmap2, c2) ->
  forall vme m0 s1', valid_state pmap glob_size rsp rip Slots Addr Writable Align P table1 rmap1 vme m0 s1 s1' ->
  extend_mem (emem s1) (emem s1') rip global_data ->
  wf_sao rsp (emem s1') sao ->
  exists s2' vme', [/\
    esem P' rip c2 s1' = ok s2',
    valid_state pmap glob_size rsp rip Slots Addr Writable Align P table2 rmap2 vme' m0 s2 s2' &
    vme =[table1.(vars)] vme'].


Lemma valid_state_wf_table_vars pmap rsp Slots Addr Writable Align table1 rmap1 vme m0 s1 s1' :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table1 rmap1 vme m0 s1 s1' ->
  wf_table_vars table1 rmap1.
Proof.
  move=> hv; split.
  + by apply hv.(vs_wf_table).(wft_vars).
  + by apply hv.(vs_wf_region).(wfr_vars_zone).
  by apply hv.(vs_wf_region).(wfr_vars_status).
Qed.

Local Lemma Hassgn_aux : sem_Ind_assgn P ePi_r.
Proof using P'_globs hsaparams.
  move=> s1 s1' r tag ty e v v' hv htr hw pmap rsp Slots Addr Writable Align table1 rmap1 table2 rmap2 ii1 c2 hpmap hwf sao /=.
  case: ifPn => [/is_aarrP [ws [n ?]]| _ ]; t_xrbindP.
  + move=> -[[{}table2 {}rmap2] i2'] halloc /=
      [<- <- <-] {c2} vme m0 s2 hvs hext hsao; subst ty.
    have [s2' [vme' [hs2' hvs' vme_eq]]] :=
      alloc_array_move_initP hwf.(wfsl_no_overflow) hwf.(wfsl_disjoint) hwf.(wfsl_align)
        hpmap P'_globs hsaparams ii1 hvs hv htr hw halloc.
    by exists s2', vme'; split => //; rewrite esem1.
  t_xrbindP=> ote hsym.
  case hote: (match ote with | Some _ => _ | _ => _ end) => [table1' oe].
  t_xrbindP=> e' he1 [{}rmap2 r'] hax /=
    hupdate <- <- {c2} vme m0 s2 hvs hext hsao.
  have [ve' [hve' htr']] := alloc_eP hwf.(wfsl_no_overflow) hwf.(wfsl_align) hpmap hvs he1 hv htr.
  have htyv':= truncate_val_has_type htr.
  have [s2' /= hw' hvs']:= alloc_lvalP hwf.(wfsl_no_overflow) hwf.(wfsl_disjoint) hwf.(wfsl_align) hpmap hax hvs htyv' hw.
  have /vs_wf_table hwft1 := hvs.
  have [vme' [hwft1'' vme_eq hsubset]] :=
    wf_table_update_table hv (truncate_value_uincl htr) hw hsym hote hupdate hwft1.
  exists s2', vme'; split=> //.
  + by rewrite LetK /sem_assgn P'_globs hve' /= htr' /=.
  by apply: (valid_state_eq_on _ _ hwft1'' hvs'); rewrite remove_binding_lval_vars.
Qed.

Local Lemma Hopn_aux : sem_Ind_opn P ePi_r.
Proof using P'_globs hshparams hsaparams is_move_opP.
  move=> s1 s2 t o xs es.
  rewrite /sem_sopn; t_xrbindP=> vs va hes hop hw pmap rsp Slots Addr Writable Align table1 rmap1 table2 rmap2 ii1 c2 hpmap hwf sao /=.
  case heq : is_protect_ptr_fail => [[[r e] msf] | ].
  + have [[ws [len ?]]?? {heq}]:= is_protect_ptr_failP heq; subst o xs es.
    t_xrbindP=> -[{}rmap2 i] hi /=
      <- <- <- {table2 c2} vme m0 s1' hvs hext hsao.
    move: hes => /=; t_xrbindP => ve hve _ vmsf hvmsf <- ?; subst va.
    move: hop; rewrite /exec_sopn /= /sopn_sem /sopn_sem_ /= /se_protect_ptr_fail_sem.
    t_xrbindP => a1 a ha wmsf /to_wordI [sz' [w']] [? hwmsf] /eqP ???; subst wmsf a1 vs vmsf.
    move: hw => /=; t_xrbindP => s2' hwr ?; subst s2'.
    have := alloc_protect_ptrP hwf.(wfsl_no_overflow) hwf.(wfsl_align) hpmap P'_globs (ii:=ii1) hshparams hvs hve hvmsf _ _ hwr hi.
    move=> /(_ (arr_size ws len)); rewrite /truncate_val /= hwmsf /= ha => -[] // s2' [] hsem hvs2.
    by exists s2', vme; split=> //; rewrite LetK.
  case: is_swap_arrayP => {heq} [[ws [len heq]] | _]; t_xrbindP.
  + subst o => -[{}rmap2 i] halloc /=
      <- <- <- {table2 c2} vme m0 s1' hvs ??.
    have [s2' [hsem hvs2]] := alloc_array_swapP hpmap P' hsaparams ii1 hvs hes hop hw halloc.
    by exists s2', vme; split=> //; rewrite esem1.
  case hdeclassify: is_declassify_array.
  + t_xrbindP => i ok_i <-{rmap2} <-{table2} <-{c2} vme m0 s1' hvs hext hsao.
    case: o hop hdeclassify => // - [] // - [] // ws len hop _.
    case: es hes ok_i => // - [] // arg [] // /=; t_xrbindP => arr ok_arr ? arr_local; subst.
    case => sr status /get_sub_region_statusP[] ok_sr.
    have ok_rmap1 := hvs.(vs_wf_region).
    case/ok_rmap1.(wfr_ptr): (ok_sr) => pk [] ok_pk hpk ->{status}.
    rewrite ok_pk; t_xrbindP => /check_validP arg_valid.
    case => p ofs /addr_from_pkP ok_addr /ok_inj <-{i}.
    move: ok_addr => /(_ true _ _ (hpmap.(wf_locals) ok_pk) hpk (ok_rmap1.(wfr_wf) ok_sr)).
    case => addr; t_xrbindP => vaddr ok_vaddr ok_addr ok_sub_region.
    rewrite /sem_sopn /= /get_gvar /= ok_vaddr /= /sem_sop2 /= ok_addr /= truncate_word_u /=.
    move: hop hw; rewrite /exec_sopn /= truncate_word_u /=; t_xrbindP => - [] arr' ok_arr' _ <-{vs}.
    case: xs => // /ok_inj<-.
    by eexists _, _; split; first reflexivity; last reflexivity.
  clear hdeclassify.
  t_xrbindP=> {}table2 ok_table2 es' he [{}rmap2 xs'] ha /=
    <- <- <- {c2} vme m0 s1' hvs hext hsao.
  have [s2' /= hw' hvs2] := alloc_lvalsP hwf.(wfsl_no_overflow) hwf.(wfsl_disjoint) hwf.(wfsl_align) hpmap ha hvs (sopn_toutP hop) hw.
  have hsem': esem P' rip [:: MkI ii1 (Copn xs' t o es')] s1' = ok s2'.
  + rewrite esem1 /=.
    rewrite /sem_sopn P'_globs.
    have [va' [ok_va' hop']] := exec_sopn_truncate_val hop.
    have [vs3 [ok_vs3 htr']] := alloc_esP hwf.(wfsl_no_overflow) hwf.(wfsl_align) hpmap hvs he hes ok_va'.
    by rewrite ok_vs3 /= (truncate_val_exec_sopn htr' hop').
  have: table2 = remove_binding_lvals table1 xs \/
    exists r e op, [/\ xs = [:: r], es = [:: e], o = Oasm op & is_move_op op].
  + move=> {he ha hes hop hw hsem' hvs2}.
    case: xs ok_table2 => [|r xs]; first by move=> [<-]; left.
    case: xs => [|??]; last by move=> [<-]; left.
    case: o => [?|?|op]; [by move=> [<-]; left..|].
    case: es => [|e es]; first by move=> [<-]; left.
    case: es => [|??]; last by move=> [<-]; left.
    case: ifP => hmove; last by move=> [<-]; left.
    move=> _; right.
    by exists r, e, op; split.
  case.
  + move=> ->.
    by exists s2', vme; split.
  move=> [r [e [op [??? hmove]]]]; subst xs es o.
  move: ok_table2; rewrite hmove.
  t_xrbindP=> ote hsym.
  case hote: (match ote with | Some _ => _ | _ => _ end) => [table1' oe].
  move=> [hupdate].
  move: hes => /=; t_xrbindP=> v hv ?; subst va.
  have := is_move_opP hmove hop.
  move=> /List_Forall2_inv_r [v' [vs' [? [v_uincl /List_Forall2_inv_r ?]]]];
    subst vs' vs.
  move: hw => /=; t_xrbindP=> s2'' hw ?; subst s2''.
  have /vs_wf_table hwft1 := hvs.
  have [vme' [hwft2 vme_eq hsubset]] :=
    wf_table_update_table hv v_uincl hw hsym hote hupdate hwft1.
  exists s2', vme'; split=> //.
  by apply: (valid_state_eq_on _ _ hwft2 hvs2); rewrite remove_binding_lval_vars.
Qed.

End SEM.

Section IT.

Import
  ITree
  ITreeFacts
.
Import seq. (* ITree shadows [map], [cat], etc. *)
Import
  xrutt
  xrutt_facts
  rutt_extras
.
Import core_logics.

(* TODO ITreeNotations clashes with varmap notations. What should we do? *)
#[local] Notation "'let*' p ':=' c1 'in' c2" :=
  (@ITree.bind _ _ _ c1 (fun p => c2))
    (at level 61, p as pattern, c1 at next level, right associativity)
    : itree_scope.

Context
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {rE : EventRels E0}
  {rndE : with_RndEvent E0}
  {eE : with_ExtEvent E0}
  {rndE_refl : RndRels_refl rE}.

Definition sa_pre fn1 fn2 fs1 fs2 :=
  [/\ fn1 = fn2
    , extend_mem (fmem fs1) (fmem fs2) rip global_data
    , wf_args (fmem fs1) (fmem fs2) fn1 (fvals fs1) (fvals fs2)
    , value_eq_or_in_mem_args (fmem fs2) fn1 (fvals fs1) (fvals fs2)
    & alloc_ok P' fn1 (fmem fs2)
    ].

Definition sa_post (fn1 fn2 : funname) (fs1 fs2 fr1 fr2 : fstate) :=
  [/\ extend_mem (fmem fr1) (fmem fr2) rip global_data
    , wf_results (fvals fs1) (fvals fs2) fn1 (fvals fr1) (fvals fr2)
    , value_eq_or_in_mem_res (fmem fr2) fn1 (fvals fr1) (fvals fr2)
    , mem_unchanged_params_fn (fmem fs1) (fmem fs2) (fmem fr2) fn1 (fvals fs1) (fvals fs2)
    , validw (fmem fs1) =3 validw (fmem fr1)
    , validw (fmem fs2) =3 validw (fmem fr2)
    & stack_stable (fmem fs2) (fmem fr2)].

Definition sa_spec := {|
  rpreF_ := sa_pre;
  rpostF_ := sa_post;
 |}.

Section CMD.
Context (pmap : pos_map) (rsp : word Uptr) (Slots : Sv.t) (Addr : slot → word Uptr) (Writable : slot → bool)
              (Align : slot → wsize).

Context (hwf_pmap : wf_pmap pmap rsp rip Slots Addr Writable Align)
        (hwf_Slots : wf_Slots Slots Addr Writable Align).

Context (m0 m0' : mem) (mi mi' : mem)(sao : stk_alloc_oracle_t).
Context (hwf_sao : wf_sao rsp m0' sao).

Definition st_sa_pre table rmap vme s s' :=
  [/\ valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap vme m0 s s'
    , stack_stable m0' (emem s')
    , extend_mem (emem s) (emem s') rip global_data
    , validw mi =3 validw (emem s)
    & validw mi' =3 validw (emem s') ].

Definition st_sa_post table1 table2 rmap2 vme s s' :=
  exists2 vme', st_sa_pre table2 rmap2 vme' s s' & vme =[vars table1] vme'.

Let Pi i1 :=
  forall table1 rmap1 table2 rmap2 vme c2,
  alloc_i pmap local_alloc P sao (table1, rmap1) i1 = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wequiv_rec P P' tt rip sa_spec
     (st_sa_pre table1 rmap1 vme) [::i1] c2 (st_sa_post table1 table2 rmap2 vme).

Let Pi_r i := forall ii, Pi (MkI ii i).

Let Pc c1 :=
  forall table1 rmap1 table2 rmap2 vme c2,
  fmapM (alloc_i pmap local_alloc P sao) (table1, rmap1) c1 = ok (table2, rmap2, c2) ->
  wf_table_vars table1 rmap1 ->
  wequiv_rec P P' tt rip sa_spec
     (st_sa_pre table1 rmap1 vme) c1 (flatten c2) (st_sa_post table1 table2 rmap2 vme).

Lemma st_sa_pre_post vme1 table1 table2 rmap2 table3 rmap3 c1 c2:
   Sv.Subset (vars table1) (vars table2) →
   (forall vme2,
      wequiv_rec P P' tt rip sa_spec (st_sa_pre table2 rmap2 vme2) c1 c2 (st_sa_post table2 table3 rmap3 vme2)) →
   wequiv_rec P P' tt rip sa_spec (st_sa_post table1 table2 rmap2 vme1) c1 c2 (st_sa_post table1 table3 rmap3 vme1).
Proof.
  move=> hsub h s t [vme2 hvme2 heq1].
  have : wequiv_rec P P' tt rip sa_spec (st_sa_pre table2 rmap2 vme2) c1 c2 (st_sa_post table1 table3 rmap3 vme1).
  + apply wequiv_weaken with (st_sa_pre table2 rmap2 vme2) (st_sa_post table2 table3 rmap3 vme2) => //; last by apply h.
    move=> s1 s2 [vme hpre heq2]; exists vme => //.
    by apply: (eq_onT heq1); apply:eq_onI heq2.
  by apply.
Qed.

Lemma it_check_cP_concl s1 s1' s2 vme table1 rmap1 table2 rmap2 c2:
 extend_mem (emem s1) (emem s2) rip global_data →
 stack_stable m0' (emem s2) →
 validw mi =3 validw (emem s1) →
 validw mi' =3 validw (emem s2) →
 valid_state pmap glob_size rsp rip Slots Addr Writable Align P table1 rmap1 vme m0 s1 s2 →
 validw (emem s1) =3 validw (emem s1') →
 (∃ (s2' : estate) (vme' : Vm.t),
    [/\ esem P' rip c2 s2 = ok s2'
      , valid_state pmap glob_size rsp rip Slots Addr Writable Align P table2 rmap2 vme' m0 s1' s2'
      & vme =[vars table1] vme']) →
 exists2 s2' : estate, esem P' rip c2 s2 = ok s2' & st_sa_post table1 table2 rmap2 vme s1' s2'.
Proof using hwf_Slots.
  move=> hext hstable hvalw hvalw' hvalid hvalw1  [s2' [vme' [hsem' hvalid' heq]]]; exists s2' => //.
  have hvalw2 : validw (emem s2) =3 validw (emem s2').
  + by apply: esem_validw_stable_sprog hsem'.
  exists vme' => //; split => //.
  + apply: (stack_stable_trans hstable).
    by apply: esem_stack_stable_sprog hsem'.
  + by apply: (valid_state_extend_mem hwf_Slots hvalid hext hvalid').
  + by move=> ???; rewrite hvalw hvalw1.
  by move=> ???; rewrite hvalw' hvalw2.
Qed.

Lemma st_sa_pre_incl table2 table2' rmap2 rmap2' s1 s2 vme :
  wf_table_vars table2' rmap2' →
  wfr_STATUS rmap2' vme  →
  incl_table table2' table2 →
  Incl rmap2' rmap2 →
  st_sa_pre table2 rmap2 vme s1 s2 →
  st_sa_pre table2' rmap2' vme s1 s2.
Proof.
  move=> [hvars hvarsz hvarss] wfr_status hinclt hincl [hvs' hstable hext hvalw hvalw'].
  split => //.
  apply: valid_state_Incl_gen (hvs') => //.
  apply (wf_table_incl hinclt) => //.
  by apply: vs_wf_table hvs'.
Qed.

Lemma st_sa_post_incl table1 table2 table2' rmap2 rmap2' s1 s2 vme :
  wf_table_vars table2' rmap2' →
  (forall vme, wft_DEF table2'.(vars) vme → wfr_STATUS rmap2' vme) →
  Sv.Subset table2'.(vars) table2.(vars) →
  incl_table table2' table2 →
  Incl rmap2' rmap2 →
  st_sa_post table1 table2 rmap2 vme s1 s2 →
  st_sa_post table1 table2' rmap2' vme s1 s2.
Proof.
  move=> hvarst wfr_status hsub hinclt hincl [vme' hpre heq].
  exists vme' => //.
  apply: st_sa_pre_incl (hpre) => //.
  case: hpre => hvs' _ _ _ _.
  apply wfr_status.
  by apply: subset_vars_wft_DEF hvs'.(vs_wf_table).(wft_def).
Qed.

(* Bytes de un arreglo fuente y lectura de la memoria stack en el puntero
   correspondiente.  [value_in_mem] da la igualdad byte a byte; aca se levanta
   a [encode_val] / [read_wseq_e]. *)
Lemma value_in_mem_encode_arr m n (a : WArray.array n) p bss :
  value_in_mem m (Varr a) (Vword p) ->
  encode_val (carr n) (Varr a) = ok bss ->
  read_wseq_e m p n = ok bss.
Proof.
  move=> [q [heq hread]] hb.
  inversion heq; subst q; clear heq.
  move: hb; rewrite /encode_val /= WArray.castK /= => /mapM_Forall2 hf.
  rewrite /read_wseq_e.
  elim: hf => [|i b l l' hi hl ih] /=.
  + done.
  + rewrite /read8 /=.
    have hi' : get_val_byte (Varr a) i = ok b.
    + rewrite /get_val_byte.
      move: hi; rewrite /WArray.get /= wsize8 Z.mul_1_r => hi.
      exact hi.
    by rewrite (hread _ _ hi') /= ih.
Qed.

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

(* [store_extern_rets] only writes at the output pointers; if those regions are
   disjoint from a fixed region [(p,n)], the values readable there are preserved. *)
Lemma value_in_mem_store_rets rets k av bss m m' vs vs_src
    (p : pointer) (n : Z) (a : WArray.array n) :
  (forall i wi li, nth_aarr rets i = Some (aarr wi li) -> 0 <= arr_size wi li) ->
  (forall i wi li pi, nth_aarr rets i = Some (aarr wi li) ->
     to_pointer (nth_value (k + i) av) = ok pi ->
     memory_model.disjoint_zrange pi (arr_size wi li) p n) ->
  vals_of_wseqs (map eval_atype rets) bss = ok vs_src ->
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
            @vals_of_wseqs_arr ws len (map eval_atype ts) bs bss' arr vs_src hfill hsrc.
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
            @vals_of_wseqs_word ws (map eval_atype ts) bs bss' v vs_src hval hsrc.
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
                    Let vs := vals_of_wseqs (map eval_atype ts) bss' in
                    ok (v :: vs)) = ok vs_src) in hsrc.
          rewrite hval in hsrc. cbn in hsrc. discriminate hsrc.
Qed.

(* Main writeback relation. *)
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
  vals_of_wseqs (map eval_atype rets) bss = ok vs_src ->
  store_extern_rets rets k av bss m = ok (m', vs) ->
  Forall3 (value_eq_or_in_mem m') (map (extern_param_of_ty pmap) rets) vs_src vs.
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
            @vals_of_wseqs_arr ws len (map eval_atype ts) bs bss' arr vs_src hfill hsrc.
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
          have hv0 := @value_in_mem_fill m mfill (arr_size ws len) arr p0 bs hb0 hbn hfill hfillm.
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
          rewrite hvs. constructor=> //. rewrite /extern_param_of_ty /value_eq_or_in_mem /=.
          exact: (@value_in_mem_store_rets ts (S k) av bss' mfill m'' vs' vs_tail
                    p0 (arr_size ws len) arr hpos_p hdisj_p htl hv0 hrec').
        - move: hsrc; rewrite /vals_of_wseqs /val_of_wseq /= hfill /=. discriminate.
      + (* aword *)
        case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e].
        - have [vs_tail [htl hvs_src]] :=
            @vals_of_wseqs_word ws (map eval_atype ts) bs bss' v vs_src hval hsrc.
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
                    Let vs := vals_of_wseqs (map eval_atype ts) bss' in
                    ok (v :: vs)) = ok vs_src) in hsrc.
          rewrite hval in hsrc. cbn in hsrc. discriminate hsrc.
Qed.

(* La firma stack de los argumentos de una externa solo tiene palabras. *)
Lemma all_is_cword_extern_args args :
  all extern_type args ->
  all is_cword (map eval_atype (map atype_to_reg args)).
Proof.
  elim: args => [|t ts ih] //=.
  move=> h; move: h; rewrite /= => /andP [ht hts].
  have -> : all is_cword (map eval_atype (map atype_to_reg ts)) = true
    by apply: ih.
  by case: t ht => [| |ws len|ws] //=.
Qed.

(* [deref_vals] coincide con [encode_vals] sobre los argumentos de una externa:
   los escalares se codifican igual y los arreglos se leen de la memoria a
   traves del puntero.  De paso se calcula la truncacion a la firma stack. *)
Lemma deref_vals_encode_args m args vs vs' bss :
  all extern_type args ->
  encode_vals (map eval_atype args) vs = ok bss ->
  Forall3 (value_eq_or_in_mem m) (map (extern_param_of_ty pmap) args) vs vs' ->
  exists vs'',
    truncate_vals (map eval_atype (map atype_to_reg args)) vs' = ok vs'' /\
    deref_vals m args vs'' = ok bss.
Proof.
  elim: args vs vs' bss => [|ty args ih].
  - move=> vs vs' bss _.
    case: vs => [|v vs].
    + case: vs' => [|v' vs'].
      * move=> henc hf.
        have hb : bss = [::].
        + by move: henc; rewrite /= => /ok_inj /esym.
        subst bss.
        by exists [::].
      * by move=> _ hf; case/List_Forall3_inv: hf.
    + by move=> hbss _.
  - move=> vs vs' bss htyargs.
    case: ty htyargs => [| |ws len|ws] //=.
    + (* arreglo: [vs'] tiene un puntero y [deref_vals] lee la memoria *)
      move=> hargs.
      case: vs => [|v vs].
      * move=> henc hf; move: henc; rewrite /= => henc.
        by discriminate henc.
      case: vs' => [|v' vs'].
      * by move=> henc hf; move: hf; rewrite /= => /List_Forall3_inv.
      move=> hbss hf.
      move: hbss.
      case ha: (to_arr (arr_size ws len) v) => [a|e] /=.
      2: by move=> h; discriminate h.
      case hbm: (mapM (WArray.get Aligned AAscale U8 a)
                     (ziota 0 (arr_size ws len))) => [bs|e] /=.
      2: by move=> h; discriminate h.
      case hbss0: (encode_vals (map eval_atype args) vs) => [bss0|e] /=.
      2: by move=> h; discriminate h.
      move=> hbss.
      have hbeq : bss = bs :: bss0 by move: hbss => /ok_inj /esym.
      subst bss.
      move: hf; rewrite /= => /List_Forall3_inv [hhead htail].
      move: hhead; rewrite /extern_param_of_ty /= => hhead.
      have hv : v = Varr a := to_arrI ha. subst v.
      case: hhead => p [hv' hread]. subst v'.
      have hin : value_in_mem m (Varr a) (Vword p) by exists p; split.
      have hcv : encode_val (carr (arr_size ws len)) (Varr a) = ok bs
        by rewrite /encode_val /= WArray.castK /= hbm.
      have hrd := value_in_mem_encode_arr hin hcv.
      have [vs'' [htr hder]] := ih vs vs' bss0 hargs hbss0 htail.
      have htru : truncate_val (cword Uptr) (Vword p) = ok (Vword p).
      + by rewrite /truncate_val /= /of_val /= truncate_word_u.
      exists (Vword p :: vs''); split.
      * by rewrite /= htru /= htr.
      * have htp : to_pointer (Vword p) = ok p
          by rewrite /= truncate_word_u.
        by rewrite htp /= hrd /= hder /=.
    + (* palabra: la relacion es igualdad y [encode_val] no cambia al truncar *)
      move=> hargs.
      case: vs => [|v vs].
      * move=> henc hf; move: henc; rewrite /= => henc.
        by discriminate henc.
      case: vs' => [|v' vs'].
      * by move=> henc hf; move: hf; rewrite /= => /List_Forall3_inv.
      move=> hbss hf.
      move: hbss.
      case hw: (to_word ws v) => [w|e] /=.
      2: by move=> h; discriminate h.
      case hbss0: (encode_vals (map eval_atype args) vs) => [bss0|e] /=.
      2: by move=> h; discriminate h.
      move=> hbss.
      have hbeq : bss = LE.encode w :: bss0 by move: hbss => /ok_inj /esym.
      subst bss.
      have hbs : encode_val (cword ws) v = ok (LE.encode w)
        by rewrite /encode_val hw.
      move: hf; rewrite /= => /List_Forall3_inv [hhead htail].
      move: hhead; rewrite /extern_param_of_ty /= => hhead.
      have [v2 hv2] := encode_val_truncate_val hbs.
      have henc := encode_val_truncate_word hv2 (truncate_val_idem hv2).
      have [vs'' [htr hder]] := ih vs vs' bss0 hargs hbss0 htail.
      exists (v2 :: vs''); split.
      * by rewrite /= hhead hv2 /= htr.
      * change (Let bs := encode_val (cword ws) v2 in
                Let bss := deref_vals m args vs'' in ok (bs :: bss) =
                ok (LE.encode w :: bss0)).
        by rewrite -henc hbs /= hder.
Qed.

(* Source/stack input bridge for the positional convention: the oracle only
   sees the arguments after the outputs (a [drop]), and the target values [vs'']
   are the truncation of the allocated arguments. *)
Lemma extern_args_match_truncate m rets args vs vs' vs'' bss :
  all extern_type args ->
  encode_vals (map eval_atype (extern_inputs rets args))
              (extern_input_values rets vs) = ok bss ->
  Forall3 (value_eq_or_in_mem m) (map (extern_param_of_ty pmap) args) vs vs' ->
  truncate_vals (map eval_atype (map atype_to_reg args)) vs' = ok vs'' ->
  deref_vals m (extern_inputs rets args)
              (extern_input_values rets vs'') = ok bss.
Proof.
  move=> hty henc hrel htr.
  have hty' : all extern_type (drop (extern_num_outs rets) args).
    exact: all_drop hty.
  rewrite (extern_inputs_drop rets args)
          (extern_input_values_drop rets vs) in henc.
  have hrel' : Forall3 (value_eq_or_in_mem m)
      (map (extern_param_of_ty pmap) (drop (extern_num_outs rets) args))
      (drop (extern_num_outs rets) vs) (drop (extern_num_outs rets) vs').
    have := Forall3_drop (R := value_eq_or_in_mem m)
      (extern_num_outs rets) hrel.
    by rewrite !map_drop; apply.
  have htrs : truncate_vals
      (map eval_atype (map atype_to_reg (drop (extern_num_outs rets) args)))
      (drop (extern_num_outs rets) vs') =
      ok (drop (extern_num_outs rets) vs'').
    have := @truncate_vals_drop
      (map eval_atype (map atype_to_reg args)) vs' vs''
      (extern_num_outs rets) htr.
    by rewrite -!map_drop.
  have [vs2' [htr2 hder2]] :=
    @deref_vals_encode_args m (drop (extern_num_outs rets) args)
      (drop (extern_num_outs rets) vs) (drop (extern_num_outs rets) vs')
      bss hty' henc hrel'.
  have hvs2' : vs2' = drop (extern_num_outs rets) vs''.
    by move: htrs; rewrite htr2 => /ok_inj.
  rewrite hvs2' in hder2.
  by rewrite (extern_inputs_drop rets args)
             (extern_input_values_drop rets vs'').
Qed.

Lemma alloc_extern_argP table rmap vme m0_ s1 s2 ty e e' v :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P
    table rmap vme m0_ s1 s2 ->
  alloc_extern_arg pmap rmap ty e = ok e' ->
  sem_pexpr true gd s1 e = ok v ->
  exists v',
    sem_pexpr true [::] s2 e' = ok v' /\
    value_eq_or_in_mem (emem s2) (extern_param_of_ty pmap ty) v v'.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap pmap rip rsp sip spp wsw.
  move=> hvs.
  rewrite /alloc_extern_arg.
  t_xrbindP=> -[rmap2 [bsr e2]] halloc <- hsem.
  have [v' [hv' hrel]] := alloc_call_arg_aux_uincl hwf_pmap hvs halloc hsem.
  by exists v'.
Qed.

Lemma Forall3_map A B C D (f : A -> B) (R : B -> C -> D -> Prop) la lb lc :
  Forall3 (fun a c d => R (f a) c d) la lb lc ->
  Forall3 R (map f la) lb lc.
Proof.
  elim => [|a b c la0 lb0 lc0 H _ ih].
  - by constructor.
  - by constructor.
Qed.

Lemma alloc_extern_argP_swap table rmap vme m0_ s1 s2 ty e e' v :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P
    table rmap vme m0_ s1 s2 ->
  alloc_extern_arg pmap rmap ty e = ok e' ->
  sem_pexpr true gd s1 e = ok v ->
  exists v',
    value_eq_or_in_mem (emem s2) (extern_param_of_ty pmap ty) v v' /\
    sem_pexpr true [::] s2 e' = ok v'.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data
            hwf_pmap pmap rip rsp sip spp wsw.
  move=> hvs ha hs.
  have [v' [hs' hrel]] := alloc_extern_argP hvs ha hs.
  by exists v'; split.
Qed.

Lemma Forall2_sem_pexprs wdb gd s es vs :
  List.Forall2 (fun e v => sem_pexpr wdb gd s e = ok v) es vs ->
  sem_pexprs wdb gd s es = ok vs.
Proof.
  move=> hf.
  elim: hf => {es vs} [|e v es vs he hs ih] /=.
  + done.
  rewrite /sem_pexprs; apply/mapM_cons; split; first exact: he.
  exact: ih.
Qed.

Lemma alloc_extern_args_aux table rmap vme m0_ s1 s2 args es es' vs :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P
    table rmap vme m0_ s1 s2 ->
  Forall3 (fun ty e e' => alloc_extern_arg pmap rmap ty e = ok e')
    args es es' ->
  List.Forall2 (fun e v => sem_pexpr true gd s1 e = ok v) es vs ->
  exists vs',
    sem_pexprs true [::] s2 es' = ok vs' /\
    Forall3 (value_eq_or_in_mem (emem s2))
      (map (extern_param_of_ty pmap) args) vs vs'.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data
            hwf_pmap pmap rip rsp sip spp wsw.
  move=> hvs hargs hsem2.
  have [vs' [hrel hsem']] :=
    zip_forall3
      (P := fun ty e e' => alloc_extern_arg pmap rmap ty e = ok e')
      (Q := fun e v => sem_pexpr true gd s1 e = ok v)
      (R := fun ty v v' =>
        value_eq_or_in_mem (emem s2) (extern_param_of_ty pmap ty) v v')
      (S := fun e v => sem_pexpr true [::] s2 e = ok v)
      (fun ty e e' v harg hsem => alloc_extern_argP_swap hvs harg hsem)
      hargs hsem2.
  exists vs'; split.
  - by apply: Forall2_sem_pexprs hsem'.
  - exact: (Forall3_map hrel).
Qed.

Lemma alloc_extern_argsP table rmap vme m0_ s1 s2 args es es' vs :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P
    table rmap vme m0_ s1 s2 ->
  mapM2 (E.stk_ierror_no_var "extern: array argument must be a variable")
        (alloc_extern_arg pmap rmap) args es = ok es' ->
  sem_pexprs true gd s1 es = ok vs ->
  exists vs',
    sem_pexprs true [::] s2 es' = ok vs' /\
    Forall3 (value_eq_or_in_mem (emem s2))
      (map (extern_param_of_ty pmap) args) vs vs'.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data
            hwf_pmap pmap rip rsp sip spp wsw.
  move=> hvs hmap0 hsem0.
  have hargs : Forall3
    (fun ty e e' => alloc_extern_arg pmap rmap ty e = ok e') args es es'.
  + by move/mapM2_Forall3: hmap0.
  have hsem2 := mapM_Forall2 hsem0.
  exact: alloc_extern_args_aux hvs hargs hsem2.
Qed.

Lemma value_eq_or_in_mem_param_w m b ty (v v' : value) :
  value_eq_or_in_mem m (extern_param_of_ty_w pmap b ty) v v'
  = value_eq_or_in_mem m (extern_param_of_ty pmap ty) v v'.
Proof. by case: ty. Qed.

(* [alloc_extern_args] threads the region map and marks output arguments
   writable.  We recover the target expressions, the value relation, the
   sub-region/address link and the variable-zone facts needed by the writeback. *)
Lemma test_word (ws : wsize) ts k av bs bss m m' vs v :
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

Lemma vals_of_wseqs_aword_error (ws : wsize) ts bs bss e :
  val_of_wseq (eval_atype (aword ws)) bs = Error e ->
  vals_of_wseqs [seq eval_atype t | t <- aword ws :: ts] (bs :: bss) = Error e.
Proof.
  move=> h.
  rewrite /vals_of_wseqs.
  cbn [map].
  by rewrite h.
Qed.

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
          @vals_of_wseqs_word ws (map eval_atype ts) bs bss' v vs_src hval hsrc.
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
        have hgoal := test_word (ws:=ws) (ts:=ts) (k:=k) (av:=av) (bs:=bs) (bss:=bss') (m:=m) (m':=m') (vs:=vs') (v:=v) hval hrec.
        by exists m', (v :: vs'). }
      { have herr := @vals_of_wseqs_aword_error ws ts bs bss' e hval.
        change (vals_of_wseqs [seq eval_atype t | t <- aword ws :: ts]
                              (bs :: bss') = ok vs_src) in hsrc.
        by rewrite herr in hsrc; discriminate hsrc. }
Qed.

Lemma exec_externfun_u_s m1 m2 name args rets vs1 vs2
    (a : sem_tuple (sc_in_s (ExternFun name args rets))) :
  extern_supported_all args rets ->
  sem_syscall_cast (ExternFun name args rets) vs2 = ok a ->
  (forall bss,
     encode_vals (map eval_atype (extern_inputs rets args))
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
         encode_vals (map eval_atype (extern_inputs rets args))
                     (extern_input_values rets vs1) = ok args_bss /\
         vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss = ok vs_src /\
         store_extern_rets rets 0 (list_ltuple a) rets_bss m2 = ok (m2', vs_stack) /\
         r1 = (m1, vs_src) /\
         r2 = (m2', vs_stack) /\
         Forall3 (value_eq_or_in_mem m2')
           (map (extern_param_of_ty pmap) rets) vs_src vs_stack)
    (exec_syscall_u m1 (ExternFun name args rets) vs1)
    (exec_syscall_s m2 (ExternFun name args rets) vs2).
Proof.
  move=> hsup hcast hderef hstore_ok hbound hdisj.
  rewrite /exec_syscall_u /exec_externfun_u /exec_syscall_s /=.
  rewrite /iassert hsup /= !bind_ret_l /=.
  case henc: (encode_vals (map eval_atype (extern_inputs rets args))
                          (extern_input_values rets vs1)) => [bss|e] /=.
  { case hcast0: (sem_syscall_cast (ExternFun name args rets) vs2) => [a0|e0] /=.
    { have hcast2 : a = a0 by congruence.
      subst a0. rewrite /= !bind_ret_l /=.
      rewrite /sem_syscall_s_deref /exec_extern_s_deref /=.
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
        { case hvt: (vals_to_tuple (sc_out_s (ExternFun name args rets)) vs) => [t|e3] /=.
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
              @list_ltuple_vals_to_tuple (sc_out_s (ExternFun name args rets)) vs hdef hty'.
            rewrite hvt' in hvt. discriminate hvt. } }
        { have [m2'' [vs'' hok]] := hstore_ok rets_bss vs_src hsrc.
          rewrite hok in hstore. discriminate hstore. } }
      { by rewrite bind_throw; apply: lxrutt_throw_l. } }
    { rewrite hcast in hcast0. discriminate hcast0. } }
  { by rewrite !bind_throw; apply: lxrutt_throw_l. }
Qed.

Lemma alloc_extern_argsP_out (table : table) (rmap : region_map) (vme : Vm.t) (m0_ : mem) (s1 s2 : estate)
    (rets : seq atype) (i : nat) (args : seq atype) (es : pexprs)
    (rmap2 : region_map) (srs : seq (option (bool * sub_region) * pexpr)) (vs : values) :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap vme m0_ s1 s2 ->
  alloc_extern_args pmap rmap rets i args es = ok (rmap2, srs) ->
  sem_pexprs true gd s1 es = ok vs ->
  exists vs',
    sem_pexprs true [::] s2 (map snd srs) = ok vs' /\
    Forall3 (value_eq_or_in_mem (emem s2)) (map (extern_param_of_ty pmap) args) vs vs' /\
    Forall3 (fun bsr varg1 varg2 => forall b sr, bsr = Some (b, sr) ->
        wf_sub_region Slots Writable Align vme sr (type_of_val varg1) /\
        forall addr, sub_region_addr Addr vme sr = ok addr -> varg2 = Vword addr)
      (map fst srs) vs vs' /\
    List.Forall (fun bsr => forall b sr, bsr = Some (b, sr) -> wf_vars_zone table.(vars) sr.(sr_zone)) (map fst srs) /\
    Forall3 (fun bsr varg1 e' => forall b sr, bsr = Some (b, sr) ->
        exists x, e' = Pvar x /\ type_of_val varg1 = eval_atype x.(gv).(vtype))
      (map fst srs) vs es.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap pmap rip rsp sip spp wsw.
  move=> hvs. move: i rmap rmap2 srs vs hvs.
  elim: args es => [|ty tys ih] [|e es'] i rmap rmap2 srs vs hvs //=.
  - move=> halloc hsem.
    simpl in halloc. simpl in hsem.
    inversion halloc; subst rmap2 srs.
    inversion hsem; subst vs.
    exists [::]. split.
    + by [].
    + split; first by constructor.
      split; first by constructor.
      split; first by constructor.
      by constructor.
  - move=> halloc hsem.
    move: halloc. rewrite /alloc_extern_args /alloc_extern_arg_info /=.
    move=> halloc.
    move: halloc. apply: rbindP => -[rmap1 [bsr e']] harg halloc2.
    move: halloc2. apply: rbindP => -[rmap2' srs'] hrec hfin.
    move: hfin => /ok_inj hfin. inversion hfin. subst. clear hfin.
    move: hsem. rewrite /=. t_xrbindP=> v1 hv1 vs1 hvs1 <-.
    have [v2 [hv2 heqinmem]] := alloc_call_arg_aux_uincl hwf_pmap hvs harg hv1.
    rewrite value_eq_or_in_mem_param_w in heqinmem.
    have [haddr1 _ htype1] := alloc_call_arg_aux_sub_region hwf_pmap hvs harg hv1 hv2.
    have hvarsz0 := hvs.(vs_wf_region).(wfr_vars_zone).
    have hwfsr0 := hvs.(vs_wf_region).(wfr_wf).
    have hwfst0 := hvs.(vs_wf_region).(wfr_status).
    have hvarss0 := hvs.(vs_wf_region).(wfr_vars_status).
    have [hwf1 hwfst1] := alloc_call_arg_aux_wfr_STATUS hwfsr0 hwfsr0 hwfst0 harg.
    have hvarss1 := wfr_VARS_STATUS_alloc_call_arg_aux harg hvarsz0 hvarsz0 hvarss0.
    have [hincl1 _ _] := alloc_call_arg_aux_incl (fun r h => h) harg.
    have hvs' := valid_state_incl hincl1 hwfst1 hvarss1 hvs.
    have hvarsz1 : forall b sr, bsr = Some (b, sr) -> wf_vars_zone table.(vars) sr.(sr_zone).
      exact: (alloc_call_arg_aux_wfr_VARS_ZONE_sub_region harg hvarsz0).
    have [vs2 [hvsem2 [heqinmems [haddr2 [hvarsz2 htype2]]]]] := ih es' (S i) rmap1 rmap2 srs' vs1 hvs' hrec hvs1.
    exists (v2 :: vs2).
    rewrite /= hv2 /= hvsem2 /=.
    split; first by [].
    split; first by constructor.
    split; first by constructor.
    split; first by constructor.
    by constructor.
Qed.

(* The [i]-th array result is an output argument, so it is one of the first
   [extern_num_outs] arguments. *)
Lemma nth_aarr_is_output rets i w l :
  nth_aarr rets i = Some (aarr w l) ->
  extern_is_output rets i = true.
Proof.
  move: i. elim: rets => [|t ts ih] i //=.
  case: t => [| |ws len|ws] /=.
  - by apply ih.
  - by apply ih.
  - case: i => [|i] /=.
    + by move=> _; rewrite /extern_is_output /extern_num_outs /=.
    + move=> h. apply Nat.ltb_lt.
      have := ih i h.
      rewrite /extern_is_output /extern_num_outs /= => /Nat.ltb_lt hi.
      by rewrite -Nat.succ_lt_mono.
  - by apply ih.
Qed.

(* Matching array result / declared argument type. *)
Lemma extern_outputs_compat_nth_eval args rets i w l :
  extern_outputs_compat args rets ->
  nth_aarr rets i = Some (aarr w l) ->
  exists ty, oseq.onth args i = Some ty /\ eval_atype ty = eval_atype (aarr w l).
Proof.
  move: i args. elim: rets => [|t ts ih] i args //=.
  case: t => [| |ws len|ws] /=.
  - by apply ih.
  - by apply ih.
  - case: i => [|i].
    + case: args => [|a args] //=.
      move=> /andP [/eqP hty _] hnth.
      move: hnth => [= <- <-].
      by exists a.
    + case: args => [|a args] //=.
      move=> /andP [_ hc] hnth.
      by apply: ih hc hnth.
  - by apply ih.
Qed.

(* The new run-time check gives the actual type of every output variable. *)
Lemma check_extern_outputsP args es n :
  check_extern_outputs args es n ->
  forall i, (i < n)%nat ->
    exists ty e x, [/\
      oseq.onth args i = Some ty,
      oseq.onth es i = Some e,
      e = Pvar x,
      eval_atype (vtype x.(gv)) = eval_atype ty &
      extern_output_bound ty].
Proof.
  elim: n args es => [|n ih] args es //=.
  case: args => [|ty args] //=.
  case: es => [|e es] //=.
  case: e => //= x.
  move=> /andP [/andP [/eqP hty hbnd] hrec] [|i] //=.
  - by exists ty, (Pvar x), x.
  - move=> hi; exact: ih args es hrec i hi.
Qed.

Lemma extern_output_boundP ws len :
  extern_output_bound (aarr ws len) = true ->
  0 < arr_size ws len < wbase Uptr.
Proof.
  move=> /andP [/Z.ltb_lt h0 /Z.ltb_lt hn].
  by split.
Qed.

(* Every output argument (an array in the positional prefix) gets a sub-region
   in [srs], hence a [Some] entry. *)
Lemma alloc_extern_args_onth_output_srs rmap rets k i ws len args es rmap2 srs :
  alloc_extern_args pmap rmap rets k args es = ok (rmap2, srs) ->
  extern_is_output rets (k + i) = true ->
  oseq.onth args i = Some (aarr ws len) ->
  exists sr e, oseq.onth srs i = Some (Some (true, sr), e).
Proof.
  move: rmap k args es rmap2 srs.
  elim: i => [|i ih] rmap k args es rmap2 srs.
  - move=> hargs hout honth.
    move: hargs honth.
    case: args => [|ty tys] //=.
    case: ty => [| |ws0 len0|ws0] //=.
    move=> hargs honth.
      case: es hargs => [|e es] //=.
      move=> hargs.
      rewrite addn0 in hout.
      move: hargs. rewrite /alloc_extern_args /alloc_extern_arg_info /=.
      move=> hargs.
      rewrite hout /= in hargs.
      move: hargs. apply: rbindP => -[rmap0 [bsr e2]] harg halloc2.
      move: halloc2. apply: rbindP => -[rmap1 srs'] hrec hfin.
      move: hfin => /ok_inj hfin. inversion hfin. subst. clear hfin.
      have [sr0 hbsr] := alloc_call_arg_aux_not_None harg erefl.
      exists sr0, e2.
      by rewrite /= hbsr.
  - move=> hargs hout honth.
    move: hargs honth.
    case: args => [|ty tys] //=.
    case: ty => [| |ws0 len0|ws0] //=;
      move=> hargs honth;
      case: es hargs => [|e es] //=;
      move=> hargs;
      move: hargs; rewrite /alloc_extern_args /=;
      move=> hargs;
      move: hargs; apply: rbindP => -[rmap0 r] harg halloc2;
      move: halloc2; apply: rbindP => -[rmap1 srs'] hrec hfin;
      move: hfin => /ok_inj hfin; inversion hfin; subst; clear hfin;
      rewrite addnS -addSn in hout;
      have [sr [e2 hsrs]] := ih rmap0 (S k) tys es rmap2 srs' hrec hout honth;
      by exists sr, e2; rewrite /= hsrs.
Qed.

Lemma alloc_extern_args_writable rmap rets k args es rmap2 srs :
  alloc_extern_args pmap rmap rets k args es = ok (rmap2, srs) ->
  List.Forall (fun bsr => forall sr, bsr = Some (true, sr) ->
    sr.(sr_region).(r_writable)) (map fst srs).
Proof.
  elim: args es rmap k rmap2 srs => [|ty tys ih] [|e es] rmap k rmap2 srs //=.
  - by move=> [_ <-]; constructor.
  rewrite /alloc_extern_arg_info.
  apply: rbindP => -[rmap1 [bsr e2]] harg.
  apply: rbindP => -[rmap3 srs'] hrec hfin.
  move: hfin => /ok_inj hfin; inversion hfin; subst; clear hfin.
  have {}ih := ih _ _ _ _ _ hrec.
  constructor=> //.
  by apply (alloc_call_arg_aux_writable harg).
Qed.


Lemma extern_outputs_compat_nth_lt args rets i w l :
  extern_outputs_compat args rets ->
  nth_aarr rets i = Some (aarr w l) ->
  (i < seq.size args)%nat.
Proof.
  move: i args. elim: rets => [|t ts ih] i args //=.
  case: t => [| |ws len|ws] /=.
  - by apply ih.
  - by apply ih.
  - case: i => [|i] /=.
    + move=> hc hnth. case hEa: args => [|a0 args0].
      * rewrite hEa in hc; rewrite /extern_outputs_compat /= in hc; by [].
      * rewrite /=. by apply ltn0Sn.
    + move=> hc hnth. case hEa: args => [|a0 args0].
      * rewrite hEa in hc; rewrite /extern_outputs_compat /= in hc; by [].
      * rewrite hEa in hc; rewrite /extern_outputs_compat /= in hc.
        case: (eval_atype a0 == eval_atype (aarr ws len)) hc => //= hc.
        by rewrite ltnS; exact: ih i args0 hc hnth.
  - by apply ih.
Qed.

Lemma alloc_extern_args_bound args es rets i w l :
  extern_outputs_compat args rets ->
  check_extern_outputs args es (seq.size args) ->
  nth_aarr rets i = Some (aarr w l) ->
  0 < arr_size w l < wbase Uptr.
Proof.
  move=> hcompat hout hnth.
  have hi_size : (i < seq.size args)%nat :=
    @extern_outputs_compat_nth_lt args rets i w l hcompat hnth.
  have [ty [e [x [honth [honthe [he [heval hbnd]]]]]]] :=
    @check_extern_outputsP args es (seq.size args) hout i hi_size.
  have [ty' [honth' heval']] :=
    @extern_outputs_compat_nth_eval args rets i w l hcompat hnth.
  have hty : ty = ty'.
    by move: honth'; rewrite honth => /Some_inj.
  subst ty'.
  move: heval' hbnd.
  clear honth honth' heval.
  case: ty => [| |ws' len'|ws'].
  - move=> heq hb; rewrite /eval_atype /= in heq; discriminate heq.
  - move=> heq hb; rewrite /eval_atype /= in heq; discriminate heq.
  - move=> heq hb.
    rewrite /eval_atype /= in heq.
    inversion heq; subst.
    exact: @extern_output_boundP ws' len' hb.
  - move=> heq hb; rewrite /eval_atype /= in heq; discriminate heq.
Qed.

Lemma truncate_vals_nth_word tys vs vs' i d :
  truncate_vals tys vs = ok vs' ->
  (i < size tys)%nat ->
  nth (cword Uptr) tys i = cword Uptr ->
  exists w, nth d vs' i = Vword (s:=Uptr) w.
Proof.
  move=> htr hi hnth.
  move: htr; rewrite /truncate_vals => htr.
  have h := mapM2_nth htr (cword Uptr) d d.
  move: h => /(_ _ i hi) h.
  rewrite hnth in h.
  move: h => /truncate_val_typeE [w [ws' [w' [h1 h2 h3]]]].
  by exists w.
Qed.

Lemma truncate_vals_nth_eq tys vs vs' i d d' w :
  truncate_vals tys vs = ok vs' ->
  (i < size tys)%nat ->
  nth (cword Uptr) tys i = cword Uptr ->
  nth d vs i = Vword (s:=Uptr) w ->
  nth d' vs' i = Vword (s:=Uptr) w.
Proof.
  move=> htr hi hnth hv.
  move: htr; rewrite /truncate_vals => htr.
  have h := mapM2_nth htr (cword Uptr) d d'.
  move: h => /(_ _ i hi) h.
  rewrite hnth hv /truncate_val /of_val /= truncate_word_u /= in h.
  by move: h => [h]; rewrite -h.
Qed.

Lemma eval_atype_aarr_inv ty w l :
  eval_atype ty = eval_atype (aarr w l) ->
  exists w' l', ty = aarr w' l'.
Proof.
  case: ty => [| |w' l'|w'] h; try (rewrite /eval_atype /= in h; discriminate h).
  by exists w', l'.
Qed.

Lemma nth_eval_atype_to_reg args i w l :
  oseq.onth args i = Some (aarr w l) ->
  nth (cword Uptr) [seq eval_atype (atype_to_reg t) | t <- args] i = cword Uptr.
Proof.
  move=> honth.
  have hi : (i < size args)%nat := onth_size honth.
  have hnth : nth (aarr w l) args i = aarr w l.
    have h := oseq.onth_nth_size (aarr w l) hi.
    rewrite honth in h.
    by move: h => /Some_inj <-.
  rewrite (nth_map (aarr w l)); last exact: hi.
  by rewrite hnth /atype_to_reg /atype_noarr /=.
Qed.

Lemma truncate_arg_ok m ty v v' bs :
  extern_type ty ->
  value_eq_or_in_mem m (extern_param_of_ty pmap ty) v v' ->
  (is_aarr ty = false -> encode_val (eval_atype ty) v = ok bs) ->
  exists v2, truncate_val (eval_atype (atype_to_reg ty)) v' = ok v2.
Proof.
  case: ty => [| |ws len|ws] //=.
  - move=> _ [p [-> _]] _.
    exists (Vword p).
    by rewrite /truncate_val /of_val /= truncate_word_u.
  - move=> _ <- /(_ erefl) henc.
    rewrite /atype_to_reg /atype_noarr /=.
    by apply: (encode_val_truncate_val henc).
Qed.

Lemma truncate_inputs_ok m args vs vs' bss :
  all extern_type args ->
  encode_vals [seq eval_atype t | t <- args] vs = ok bss ->
  Forall3 (value_eq_or_in_mem m) [seq extern_param_of_ty pmap t | t <- args] vs vs' ->
  exists vs'', truncate_vals [seq eval_atype (atype_to_reg t) | t <- args] vs' = ok vs''.
Proof.
  move=> hall. move: args vs vs' bss hall.
  elim=> [|ty tys ih] vs vs' bss /=.
  - move=> _ _ hf.
    case: vs hf => [|v vs] hf.
    + have [_ e2] := Forall3_inv2 hf.
      by rewrite e2; exists [::].
    + by have [? [? [? [? [e1 _ _ _]]]]] := Forall3_inv2 hf.
  - move=> /andP [hty htys].
    case: vs => [|v vs] /=.
    + by move=> henc; discriminate henc.
    t_xrbindP=> bs henc bss' henc' _ hf.
    have [a [ma' [c [mc' [e1 e2 hR hf']]]]] := Forall3_inv2 hf.
    case: e1 => ea ema.
    subst vs'.
    have [v2 hv2] := @truncate_arg_ok m ty v c bs hty ltac:(rewrite ea; exact hR) (fun _ => henc).
    have [vs'' hvs''] := ih vs mc' bss' htys henc' ltac:(rewrite ema; exact hf').
    exists (v2 :: vs'').
    rewrite /truncate_vals /=.
    rewrite /truncate_vals in hvs''.
    by rewrite hv2 /= hvs'' /=.
Qed.

Lemma truncate_vals_extern_args_ok m rets args vs vs' bss :
  all extern_type args ->
  extern_outputs_compat args rets ->
  encode_vals [seq eval_atype t | t <- extern_inputs rets args]
              (extern_input_values rets vs) = ok bss ->
  Forall3 (value_eq_or_in_mem m) [seq extern_param_of_ty pmap t | t <- args] vs vs' ->
  exists vs'', truncate_vals [seq eval_atype (atype_to_reg t) | t <- args] vs' = ok vs''.
Proof.
  move=> hall. move: rets args vs vs' bss hall.
  elim=> [|t ts ih] args vs vs' bss hall /=.
  - move=> _ henc hf.
    rewrite /extern_inputs /extern_input_values /extern_num_outs /= !drop0 in henc.
    exact: (truncate_inputs_ok (args:=args) hall henc hf).
  - case ht: (is_aarr t).
    + move=> hc.
      case: args hall hc => [|a args] hall /= hc; first by [].
      move: hc => /andP [/eqP heval hc].
      move=> henc hf.
      move: hall => /= /andP [hty htys].
      have ha : is_aarr a.
      { clear -ht heval hty; move: ht heval hty; case: t => [| |w l|w] //.
        by case: a => [| |w' l'|w'] //= _ h; discriminate h. }
      rewrite /extern_inputs /extern_input_values /extern_num_outs /= ht /= in henc.
      case: vs hf henc => [|v vs] hf henc.
      * have [e1 _] := Forall3_inv2 hf.
        by discriminate e1.
      * have [a0 [ma' [c [mc' [e1 e2 hR hf']]]]] := Forall3_inv2 hf.
        case: e1 => ea ema.
        subst vs'.
        have [w [l ha']] : exists w l, a = aarr w l.
        { clear -ha; by move: ha; case: a => [| |w l|w] //=; eauto. }
        subst a.
        rewrite /= in ea. subst a0.
        have [p [hc0 _]] := hR.
        subst c.
        have [vs'' hvs''] := ih args vs mc' bss htys hc henc ltac:(rewrite ema; exact hf').
        exists (Vword p :: vs'').
        rewrite /truncate_vals /= in hvs'' *.
        by rewrite /truncate_val /of_val /= truncate_word_u /= hvs'' /=.
    + move=> hc henc hf.
      rewrite /extern_inputs /extern_input_values /extern_num_outs /= ht /= in henc.
      by apply: (ih args vs vs' bss hall hc henc hf).
Qed.

Lemma alloc_extern_res_hd table rmap vme m0_ s1 s2 srs t k r rmap1 r1 vs1 vs2 vr1 vr2 s1' :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap vme m0_ s1 s2 ->
  (match t with
   | aarr _ _ => alloc_lval_call pmap srs rmap r (Some k)
   | _ => alloc_lval_call pmap srs rmap r None
   end) = ok (rmap1, r1) ->
  Forall3 (fun bsr varg1 varg2 => forall (b:bool) (sr:sub_region), bsr = Some (b, sr) ->
    wf_sub_region Slots Writable Align vme sr (type_of_val varg1) /\
    forall addr, sub_region_addr Addr vme sr = ok addr -> varg2 = Vword (s:=Uptr) addr)
    (map fst srs) vs1 vs2 ->
  List.Forall (fun bsr => forall b sr, bsr = Some (b, sr) -> wf_vars_zone table.(vars) sr.(sr_zone)) (map fst srs) ->
  wf_result vs1 vs2 (if is_aarr t then Some k else None) vr1 vr2 ->
  value_eq_or_in_mem (emem s2) (extern_param_of_ty pmap t) vr1 vr2 ->
  write_lval true gd r vr1 s1 = ok s1' ->
  exists s2', [/\
    write_lval true [::] r1 vr2 s2 = ok s2',
    valid_state pmap glob_size rsp rip Slots Addr Writable Align P
      (remove_binding_lval table r) rmap1 vme m0_ s1' s2' &
    ~~ lv_write_mem r1].
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  move=> hvs hlval haddr hvarsz hwr heq hs1.
  have hnw : forall oi, alloc_lval_call pmap srs rmap r oi = ok (rmap1, r1) -> ~~ lv_write_mem r1.
  { move=> oi h; exact: alloc_lval_call_lv_write_mem h. }
  case: t hlval hwr heq => [| |ws len|ws] hlval hwr heq.
  1,2,4: have [s2' [hs2' hvs']] := alloc_lval_callP hwf_pmap hvs hlval haddr hvarsz hwr heq hs1;
         by exists s2'; split=> //; exact: hnw hlval.
  have [s2' [hs2' hvs']] := alloc_lval_callP hwf_pmap hvs hlval haddr hvarsz hwr heq hs1.
  by exists s2'; split=> //; exact: hnw hlval.
Qed.

Lemma alloc_extern_res_cons srs rmap t ts k r rs rmap2 rs2 :
  alloc_extern_res pmap srs rmap (t :: ts) k (r :: rs) = ok (rmap2, rs2) ->
  exists rmap1 r1 rmap3 rs3,
    (match t with
     | aarr _ _ => alloc_lval_call pmap srs rmap r (Some k)
     | _ => alloc_lval_call pmap srs rmap r None
     end) = ok (rmap1, r1) /\
    alloc_extern_res pmap srs rmap1 ts (if is_aarr t then S k else k) rs = ok (rmap3, rs3) /\
    rmap2 = rmap3 /\ rs2 = r1 :: rs3.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  rewrite /=.
  apply: rbindP => -[rmap1 r1] hlval.
  apply: rbindP => -[rmap3 rs3] hrec hfin.
  move: hfin => /ok_inj hfin; inversion hfin; subst; clear hfin.
  by exists rmap1, r1, rmap2, rs3.
Qed.

Lemma alloc_extern_resP table rmap vme m0_ s1 s2 srs rets k rs rmap2 rs2 vs1 vs2 vres1 vres2 s1' :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap vme m0_ s1 s2 ->
  alloc_extern_res pmap srs rmap rets k rs = ok (rmap2, rs2) ->
  Forall3 (fun bsr varg1 varg2 => forall (b:bool) (sr:sub_region), bsr = Some (b, sr) ->
    wf_sub_region Slots Writable Align vme sr (type_of_val varg1) /\
    forall addr, sub_region_addr Addr vme sr = ok addr -> varg2 = Vword (s:=Uptr) addr)
    (map fst srs) vs1 vs2 ->
  List.Forall (fun bsr => forall b sr, bsr = Some (b, sr) -> wf_vars_zone table.(vars) sr.(sr_zone)) (map fst srs) ->
  Forall3 (wf_result vs1 vs2) (extern_rets_cc k rets) vres1 vres2 ->
  Forall3 (value_eq_or_in_mem (emem s2)) (map (extern_param_of_ty pmap) rets) vres1 vres2 ->
  write_lvals true gd s1 rs vres1 = ok s1' ->
  exists s2', 
    write_lvals true [::] s2 rs2 vres2 = ok s2' /\
    valid_state pmap glob_size rsp rip Slots Addr Writable Align P
      (foldl remove_binding_lval table rs) rmap2 vme m0_ s1' s2'.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  move: k rs rmap rmap2 rs2 vres1 vres2 table s1 s2 s1'.
  elim: rets => [|t ts ih] k rs rmap rmap2 rs2 vres1 vres2 table s1 s2 s1' hvs.
  - case: rs => [|//] /= [<- <-] haddr hvarsz hwr heq hs1.
    inversion heq; subst.
    move: hs1 => /= [<-].
    by exists s2.
  - case: rs => [//|r rs].
    have hcc : extern_rets_cc k (t :: ts) =
        (if is_aarr t then Some k else None) ::
        extern_rets_cc (if is_aarr t then S k else k) ts.
    { by case: t. }
    rewrite hcc /=.
    move=> /alloc_extern_res_cons [rmap1 [r1 [rmap3 [rs3 [hlval [hrec [-> ->]]]]]]].
    move=> haddr hvarsz hwr heq hs1.
    case: vres1 hwr heq hs1 => [|v1 vres1] hwr heq hs1; first by inversion hwr.
    case: vres2 hwr heq => [|v2 vres2] hwr heq; first by inversion hwr.
    have [hwr1 hwrs] := List_Forall3_inv hwr.
    have [heq1 heqs] := List_Forall3_inv heq.
    move: hs1 => /=.
    t_xrbindP=> s1'' hs1'' hs1'.
    have [s2' [hs2' hvs' hnw]] := @alloc_extern_res_hd table rmap vme m0_ s1 s2 srs t k r rmap1 r1 vs1 vs2 v1 v2 s1'' hvs hlval haddr hvarsz hwr1 heq1 hs1''.
    have heqmem := esym (lv_write_memP hnw hs2').
    have hvarsz' : List.Forall (fun bsr => forall b sr, bsr = Some (b, sr) ->
                      wf_vars_zone (remove_binding_lval table r).(vars) sr.(sr_zone)) (map fst srs).
    { by rewrite remove_binding_lval_vars. }
    have heqs' : Forall3 (value_eq_or_in_mem (emem s2')) (map (extern_param_of_ty pmap) ts) vres1 vres2.
    { by rewrite heqmem. }
    have [s2'' [hs2'' hvs'']] := ih _ _ _ _ _ _ _ _ _ _ _ hvs' hrec haddr hvarsz' hwrs heqs' hs1'.
    exists s2''; split; last by rewrite /=; exact hvs''.
    by rewrite /= hs2' /= hs2''.
Qed.

(* Memory behaviour of [store_extern_rets]: validity and stack are preserved,
   and the reads outside the output ranges are unchanged. *)
Lemma store_extern_rets_mem rets k av bss m m' vs vs_src (p : pointer) :
  (forall i wi li, nth_aarr rets i = Some (aarr wi li) -> 0 <= arr_size wi li) ->
  vals_of_wseqs (map eval_atype rets) bss = ok vs_src ->
  store_extern_rets rets k av bss m = ok (m', vs) ->
  [/\ validw m =3 validw m', stack_stable m m' &
      ((forall i wi li pi, nth_aarr rets i = Some (aarr wi li) ->
          to_pointer (nth_value (k + i) av) = ok pi ->
          memory_model.disjoint_zrange pi (arr_size wi li) p (wsize_size U8)) ->
        read m' Aligned p U8 = read m Aligned p U8)].
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  elim: rets bss k m m' vs vs_src => [|t ts ih] [|bs bss'] k m m' vs vs_src hpos hsrc hrec.
  - move: hrec => /= [<- _]. by split.
  - by discriminate hsrc.
  - by discriminate hsrc.
  - move: hpos hsrc hrec.
    case: t => [| |ws len|ws] hpos hsrc hrec.
    + by move: hsrc => /=.
    + by move: hsrc => /=.
    + case hfill: (WArray.fill (arr_size ws len) bs) => [arr|e]; last first.
      { by move: hsrc; rewrite /vals_of_wseqs /val_of_wseq /= hfill /=; discriminate. }
      have [vs_tail [htl _]] :=
        @vals_of_wseqs_arr ws len (map eval_atype ts) bs bss' arr vs_src hfill hsrc.
      move: hrec => /=.
      t_xrbindP=> p0 hptr mfill hfillm [m'' vs'] hrec' hfin.
      inversion hfin; subst m' vs.
      have hszs : Z.of_nat (size bs) = arr_size ws len
        by rewrite -(WArray.fill_size hfill)
             (Z2Nat.id (arr_size ws len) (hpos O ws len (erefl _))).
      have hpos' : forall i wi li, nth_aarr ts i = Some (aarr wi li) -> 0 <= arr_size wi li.
        by move=> i wi li hty; exact: (hpos (S i) wi li hty).
      have [hv1 hss1 hr1] := ih bss' (S k) mfill m'' vs' vs_tail hpos' htl hrec'.
      split.
      * move=> al q ws'; rewrite (fill_mem_validw_eq hfillm al q ws'); exact: hv1 al q ws'.
      * exact: stack_stable_trans (fill_mem_stack_stable hfillm) hss1.
      * move=> hdisj.
        have hdisj' : forall i wi li pi, nth_aarr ts i = Some (aarr wi li) ->
            to_pointer (nth_value (S k + i) av) = ok pi ->
            memory_model.disjoint_zrange pi (arr_size wi li) p (wsize_size U8).
        { move=> i wi li pi hty hp.
          have hp' : to_pointer (nth_value (k + S i) av) = ok pi by rewrite -addSnnS; exact hp.
          exact: (hdisj (S i) wi li pi hty hp'). }
        have hptr0 : to_pointer (nth_value (k + O) av) = ok p0.
        { by rewrite addn0. }
        have hdq := hdisj O ws len p0 (erefl _) hptr0.
        rewrite (hr1 hdisj').
        apply: (fill_mem_disjoint hfillm Aligned).
        by rewrite hszs.
    + case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e]; last first.
      { change ((Let v := val_of_wseq (eval_atype (aword ws)) bs in
                    Let vs := vals_of_wseqs (map eval_atype ts) bss' in
                    ok (v :: vs)) = ok vs_src) in hsrc.
        rewrite hval in hsrc. cbn in hsrc. discriminate hsrc. }
      have [vs_tail [htl _]] :=
        @vals_of_wseqs_word ws (map eval_atype ts) bs bss' v vs_src hval hsrc.
      have [vs'' [hrec' _]] :=
        @store_extern_rets_word _ ws ts k av bs bss' m m' vs v hval hrec.
      have hpos' : forall i wi li, nth_aarr ts i = Some (aarr wi li) -> 0 <= arr_size wi li.
        by move=> i wi li hty; exact: (hpos i wi li hty).
      exact: ih bss' k m m' vs'' vs_tail hpos' htl hrec'.
Qed.

(* The source results have the type of the result signature, and every array
   result is paired with the pointer of the matching positional argument. *)
Lemma store_extern_rets_wf rets k av bss m m' vs_stack vs_src vs1 vs2 :
  (forall j w l, nth_aarr rets j = Some (aarr w l) ->
     exists addr, [/\ nth (Vbool true) vs2 (k + j) = Vword (s:=Uptr) addr,
                      nth_value (k + j) av = Vword (s:=Uptr) addr &
                      type_of_val (nth (Vbool true) vs1 (k + j)) = carr (arr_size w l)]) ->
  vals_of_wseqs (map eval_atype rets) bss = ok vs_src ->
  store_extern_rets rets k av bss m = ok (m', vs_stack) ->
  Forall3 (wf_result vs1 vs2) (extern_rets_cc k rets) vs_src vs_stack.
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  elim: rets bss k m m' vs_stack vs_src => [|t ts ih] [|bs bss'] k m m' vs_stack vs_src hnth hsrc hrec.
  - move: hrec hsrc => /= [_ <-] [<-]. by constructor.
  - by discriminate hsrc.
  - by discriminate hsrc.
  - move: hnth hsrc hrec.
    case: t => [| |ws len|ws] hnth hsrc hrec.
    + by move: hsrc => /=.
    + by move: hsrc => /=.
    + case hfill: (WArray.fill (arr_size ws len) bs) => [arr|e]; last first.
      { by move: hsrc; rewrite /vals_of_wseqs /val_of_wseq /= hfill /=; discriminate. }
      have [vs_tail [htl hvs_src]] :=
        @vals_of_wseqs_arr ws len (map eval_atype ts) bs bss' arr vs_src hfill hsrc.
      move: hrec => /=.
      t_xrbindP=> p0 hptr mfill hfillm [m'' vs'] hrec' hfin.
      inversion hfin; subst vs_stack vs_src.
      have hnth' : forall j w l, nth_aarr ts j = Some (aarr w l) ->
          exists addr, [/\ nth (Vbool true) vs2 (S k + j) = Vword (s:=Uptr) addr,
                           nth_value (S k + j) av = Vword (s:=Uptr) addr &
                           type_of_val (nth (Vbool true) vs1 (S k + j)) = carr (arr_size w l)].
      { move=> j w l hty.
        have [addr [h1 h2 h3]] := hnth (S j) w l hty.
        exists addr; split; by rewrite addSnnS. }
      have [addr [h1 h2 h3]] := hnth O ws len (erefl _).
      rewrite addn0 in h1 h2 h3.
      have hp0 : p0 = addr.
      { move: hptr; rewrite h2 /to_pointer /= truncate_word_u. by move=> [<-]. }
      subst p0.
      constructor.
      * constructor.
        - by rewrite /= h3.
        - by rewrite h1.
      * exact: ih bss' (S k) mfill m'' vs' vs_tail hnth' htl hrec'.
    + case hval: (val_of_wseq (eval_atype (aword ws)) bs) => [v|e]; last first.
      { change ((Let v := val_of_wseq (eval_atype (aword ws)) bs in
                    Let vs := vals_of_wseqs (map eval_atype ts) bss' in
                    ok (v :: vs)) = ok vs_src) in hsrc.
        rewrite hval in hsrc. cbn in hsrc. discriminate hsrc. }
      have [vs_tail [htl hvs_src]] :=
        @vals_of_wseqs_word ws (map eval_atype ts) bs bss' v vs_src hval hsrc.
      have [vs'' [hrec' hvs_stack]] :=
        @store_extern_rets_word _ ws ts k av bs bss' m m' vs_stack v hval hrec.
      subst vs_src vs_stack.
      have hnth' : forall j w l, nth_aarr ts j = Some (aarr w l) ->
          exists addr, [/\ nth (Vbool true) vs2 (k + j) = Vword (s:=Uptr) addr,
                           nth_value (k + j) av = Vword (s:=Uptr) addr &
                           type_of_val (nth (Vbool true) vs1 (k + j)) = carr (arr_size w l)].
      { by move=> j w l hty; exact: (hnth j w l hty). }
      constructor; first by [].
      exact: ih bss' k m m' vs'' vs_tail hnth' htl hrec'.
Qed.

(* After allocating the arguments, the state is still valid for the resulting
   region map, and the writable (output) regions are cleared in it. *)
Lemma alloc_extern_args_post table rmap vme m0_ s1 s2 rets i args es rmap2 srs vs :
  valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap vme m0_ s1 s2 ->
  alloc_extern_args pmap rmap rets i args es = ok (rmap2, srs) ->
  sem_pexprs true gd s1 es = ok vs ->
  [/\ valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap2 vme m0_ s1 s2,
      incl rmap2 rmap,
      (forall x sr, Mvar.get rmap.(var_region) x = Some sr ->
                    Mvar.get rmap2.(var_region) x = Some sr) &
      List.Forall2 (fun bsr varg1 => forall sr, bsr = Some (true, sr) ->
                      sub_region_cleared rmap2 vme sr) (map fst srs) vs].
Proof using Addr Align P Slots Writable asm_op ep glob_size global_data hwf_pmap hwf_Slots pmap rip rsp sip spp wsw.
  move=> hvs. move: i rmap rmap2 srs vs hvs.
  elim: args es => [|ty tys ih] [|e es'] i rmap rmap2 srs vs hvs //=.
  - move=> halloc hsem.
    inversion halloc; subst rmap2 srs.
    inversion hsem; subst vs.
    split; first exact: hvs.
    - exact: incl_refl.
    - by move=> x sr.
    - by constructor.
  - move=> halloc hsem.
    move: halloc. rewrite /alloc_extern_args /alloc_extern_arg_info /=.
    apply: rbindP => -[rmap1 [bsr e']] harg.
    apply: rbindP => -[rmap2' srs'] hrec hfin.
    move: hfin => /ok_inj hfin. inversion hfin. subst. clear hfin.
    move: hsem. rewrite /=. t_xrbindP=> v1 hv1 vs1 hvs1 <-.
    have [v2 [hv2 heqinmem]] := alloc_call_arg_aux_uincl hwf_pmap hvs harg hv1.
    have [haddr1 hclear htype1] := alloc_call_arg_aux_sub_region hwf_pmap hvs harg hv1 hv2.
    have hvarsz0 := hvs.(vs_wf_region).(wfr_vars_zone).
    have hwfsr0 := hvs.(vs_wf_region).(wfr_wf).
    have hwfst0 := hvs.(vs_wf_region).(wfr_status).
    have hvarss0 := hvs.(vs_wf_region).(wfr_vars_status).
    have [hwf1 hwfst1] := alloc_call_arg_aux_wfr_STATUS hwfsr0 hwfsr0 hwfst0 harg.
    have hvarss1 := wfr_VARS_STATUS_alloc_call_arg_aux harg hvarsz0 hvarsz0 hvarss0.
    have [hincl1 hinclr1 _] := alloc_call_arg_aux_incl (fun r h => h) harg.
    have hvs' := valid_state_incl hincl1 hwfst1 hvarss1 hvs.
    have [hvsF hinclF hinclrF hclrF] := ih es' (S i) rmap1 rmap2 srs' vs1 hvs' hrec hvs1.
    split.
    + exact: hvsF.
    + exact: incl_trans hinclF hincl1.
    + by move=> x sr /hinclr1 /hinclrF.
    + constructor=> //.
      move=> sr /[dup] /(haddr1 true) [hwf _] /hclear hincl_clear.
      apply (incl_sub_region_cleared (rmap2 := set_clear_pure rmap sr)).
      * apply /Mvar.inclP => x /=.
        case hsrx: Mvar.get => [srx|//].
        by move: hsrx => /hinclr1 /hinclrF ->.
      * by have /andP [_ +] := incl_trans hinclF hincl_clear.
      * exact: (wfr_status (wf_rmap := hvsF.(vs_wf_region))).
      * exact: (set_clear_pure_sub_region_cleared hwfsr0 hwfst0 hwf).
Qed.

(* The [ExternFun] branch allocates writable output arguments and links
   array results to the destination subregions.  This is the single remaining
   stack-allocation obligation.  An array result is written back into the
   pointer carried by the matching positional argument (see
   [store_extern_rets]), so discharging it needs a source/stack bridge for
   array outputs: the source produces a [Varr], while the target produces the
   destination [Vword] plus the filled memory.  Such a bridge must additionally
   establish that distinct output arguments do not alias, otherwise the
   sequential [store_extern_rets] fills make the earlier arrays unreadable at
   the pointer the later fill reused; [alloc_extern_args] does not yet impose
   that disjointness check (unlike [alloc_call_args], which runs
   [check_all_disj]).  The [RandomBytes] branch, and every linearization-level
   obligation for the positional convention ([store_extern_rets_match_mem] and
   [store_extern_rets_mem_unchanged]), are fully proved. *)

(* The [ExternFun] branch allocates writable output arguments and links
   array results to the destination subregions.  This is the single remaining
   stack-allocation obligation.  An array result is written back into the
   pointer carried by the matching positional argument (see
   [store_extern_rets]), so discharging it needs a source/stack bridge for
   array outputs: the source produces a [Varr], while the target produces the
   destination [Vword] plus the filled memory.  Such a bridge must additionally
   establish that distinct output arguments do not alias, otherwise the
   sequential [store_extern_rets] fills make the earlier arrays unreadable at
   the pointer the later fill reused; [alloc_extern_args] does not yet impose
   that disjointness check (unlike [alloc_call_args], which runs
   [check_all_disj]).  The [RandomBytes] branch, and every linearization-level
   obligation for the positional convention ([store_extern_rets_match_mem] and
   [store_extern_rets_mem_unchanged]), are fully proved. *)
Lemma alloc_syscall_externP ii rmap rs es rmap2 c table vme name args rets :
  (assert (extern_supported_all args rets)
     (E.stk_ierror_no_var "extern: unsupported signature") >>
   Let _ := assert (extern_outputs_compat args rets)
                   (E.stk_ierror_no_var "extern: output argument type mismatch") in
   Let _ := assert (check_extern_outputs args es (seq.size args))
                   (E.stk_ierror_no_var "extern: invalid output argument (different type or array size out of range)") in
   Let: (rmap0, srs) := alloc_extern_args pmap rmap rets 0 args es in
   Let _ := assert (check_all_disj [::] [::] srs)
                   (E.stk_ierror_no_var "extern: some writable reg ptr are not disjoint") in
   Let: (rmap1, rs0) := alloc_extern_res pmap srs rmap0 rets 0 rs in
   ok (rmap1, [:: MkI ii (Csyscall rs0 (ExternFun name args rets)
                              [seq i.2 | i <- srs])])) =
  ok (rmap2, c) ->
  wequiv_rec P P' tt rip sa_spec
    (st_sa_pre table rmap vme)
    [:: MkI ii (Csyscall rs (ExternFun name args rets) es)] c
    (st_sa_pre (remove_binding_lvals table rs) rmap2 vme).
Proof using Addr Align E E0 P P' P'_globs Slots Writable asm_op dc eE ep glob_size global_data hwf_Slots hwf_pmap local_alloc m0 m0' mi mi' pmap rE rip rndE rndE_refl rsp sip spp wE wsw.
  case Esup: (assert (extern_supported_all args rets)
          (E.stk_ierror_no_var "extern: unsupported signature")) => [u|e] /=; last by [].
  have hsup : extern_supported_all args rets by apply: assertP Esup.
  case Ecompat: (assert (extern_outputs_compat args rets)
          (E.stk_ierror_no_var "extern: output argument type mismatch")) => [u0|e] /=; last by [].
  have hcompat : extern_outputs_compat args rets by apply: assertP Ecompat.
  case Eout: (assert (check_extern_outputs args es (seq.size args))
          (E.stk_ierror_no_var "extern: invalid output argument (different type or array size out of range)")) => [u01|e] /=; last by [].
  have hout : check_extern_outputs args es (seq.size args) by apply: assertP Eout.
  t_xrbindP=> -[rmap0 srs] hargs.
  case Edisj: (assert (check_all_disj [::] [::] srs)
          (E.stk_ierror_no_var "extern: some writable reg ptr are not disjoint")) => [u1|e] /=; last by [].
  have hdisj : check_all_disj [::] [::] srs by apply: assertP Edisj.
  case hres: (alloc_extern_res pmap srs rmap0 rets 0 rs) => [[rmap1 rs0]|e] /=; last by [].
  move=> H; inversion H; subst rmap2 c.
  move=> s1 s2 [hvs hstable hext hvalw hvalw'].
  rewrite /isem_cmd_ /= /sem_syscall !bind_ret_r.
  apply: lxrutt_bind_iresult => vs1 hsem1.
  have [vs2 [hsem2 [heqinmem [haddr [hvarsz htypes]]]]] :=
    alloc_extern_argsP_out hvs hargs hsem1.
  rewrite P'_globs hsem2 /= !bind_ret_l.
  have htyargs : all extern_type args by move: hsup; rewrite /extern_supported_all => /andP [].
  case henc: (encode_vals [seq eval_atype t | t <- extern_inputs rets args]
                          (extern_input_values rets vs1)) => [args_bss0|err]; last first.
  { rewrite /fexec_syscall /mk_fstate /= !bind_bind.
    apply: (xrutt_bind (RR := fun (_ _ : mem * values) => False)); last by move=> ? ? [].
    rewrite /exec_syscall.
    apply: lxeutt_lrutt_translate_ext.
    change (lxeutt (fun (_ _ : mem * values) => False)
                   (exec_syscall_u (emem s1) (ExternFun name args rets) vs1)
                   (exec_syscall_s (emem s2) (ExternFun name args rets) vs2)).
    rewrite /exec_syscall_u /exec_externfun_u /iassert hsup /=.
    rewrite !bind_ret_l henc /=.
    rewrite !bind_throw.
    exact: lxrutt_throw_l. }
  have [vs2' htr] := truncate_vals_extern_args_ok (rets:=rets) (args:=args) htyargs hcompat henc heqinmem.
  have htr' : truncate_vals (sc_in_s (ExternFun name args rets)) vs2 = ok vs2'.
    rewrite /sc_in_s /syscall_sig_s /= -map_comp.
    exact htr.
  have [a [htup hltup]] := vals_to_tuple_truncate htr'.
  have hall : all is_cword (sc_in_s (ExternFun name args rets)).
    by rewrite /sc_in_s /syscall_sig_s /=; apply: all_is_cword_extern_args.
  have hcast : sem_syscall_cast (ExternFun name args rets) vs2 = ok a.
    apply: sem_syscall_cast_ltuple_truncate => //.
    by rewrite hltup.
  rewrite /fexec_syscall /mk_fstate /= !bind_bind.
  set RR := (fun (r1 r2 : mem * values) =>
    exists args_bss rets_bss vs_src m2' vs_stack,
      encode_vals (map eval_atype (extern_inputs rets args))
                  (extern_input_values rets vs1) = ok args_bss /\
      vals_of_wseqs [seq eval_atype t | t <- rets] rets_bss = ok vs_src /\
      store_extern_rets rets 0 (list_ltuple a) rets_bss (emem s2) = ok (m2', vs_stack) /\
      r1 = (emem s1, vs_src) /\
      r2 = (m2', vs_stack) /\
      Forall3 (value_eq_or_in_mem m2') (map (extern_param_of_ty pmap) rets) vs_src vs_stack).
  have hfa := alloc_extern_args_writable (rmap:=rmap) (rets:=rets) (k:=0) (args:=args) (es:=es) hargs.
  have key2 : forall i w l, nth_aarr rets i = Some (aarr w l) ->
      exists sr addr, [/\ nth None (map fst srs) i = Some (true, sr),
                         sr.(sr_region).(r_writable),
                         wf_sub_region Slots Writable Align vme sr (type_of_val (nth (Vbool true) vs1 i)),
                         sub_region_addr Addr vme sr = ok addr,
                         type_of_val (nth (Vbool true) vs1 i) = carr (arr_size w l),
                         nth (Vbool true) vs2 i = Vword (s:=Uptr) addr &
                         nth_value i (list_ltuple a) = Vword (s:=Uptr) addr].
  { move=> i w l hnth.
    have hii : extern_is_output rets (0 + i) = true := @nth_aarr_is_output rets i w l hnth.
    have [ty [honth heval]] := @extern_outputs_compat_nth_eval args rets i w l hcompat hnth.
    have [ws0 [len0 hty]] := @eval_atype_aarr_inv ty w l heval.
    subst ty.
    have hi : (i < size args)%nat := onth_size honth.
    have [sr [e2 hsrs]] := alloc_extern_args_onth_output_srs (k:=0) (i:=i) hargs hii honth.
    have hi_srs : (i < size srs)%nat := onth_size hsrs.
    have hnthsr : nth (None, Pconst 0) srs i = (Some (true, sr), e2).
    { have h := oseq.onth_nth srs i.
      rewrite hsrs (nth_map (None, Pconst 0)) // in h.
      by move: h => /Some_inj ->. }
    have hnthfst : nth None (map fst srs) i = Some (true, sr).
    { by rewrite (nth_map (None, Pconst 0)) // hnthsr. }
    have hi_map : (i < size (map fst srs))%nat by rewrite size_map.
    have [hwf haddr_eq] := Forall3_nth haddr None (Vbool true) (Vbool true) hi_map _ _ hnthfst.
    have [addr ok_addr] := wf_sub_region_sub_region_addr Addr hwf.
    have hv2 := haddr_eq addr ok_addr.
    have [x [hex htyx]] := Forall3_nth htypes None (Vbool true) (Pconst 0) hi_map _ _ hnthfst.
    have [ty' [e [x' [honth' honthe hex' hx' hbnd]]]] :=
      @check_extern_outputsP args es (seq.size args) hout i hi.
    have hty' : ty' = aarr ws0 len0.
    { by move: honth'; rewrite honth => /Some_inj ->. }
    have hies : (i < size es)%nat := onth_size honthe.
    have hnthe : e = nth (Pconst 0) es i.
    { have h := oseq.onth_nth es i.
      rewrite honthe (nth_map (Pconst 0)) // in h.
      exact: Some_inj h. }
    have hxx : Pvar x = Pvar x'.
    { by rewrite -hex -hnthe hex'. }
    have hxx' : x = x' by case: hxx.
    subst x'.
    have hi_t : (i < size [seq eval_atype (atype_to_reg t) | t <- args])%nat by rewrite size_map.
    have hnthc := @nth_eval_atype_to_reg args i ws0 len0 honth.
    have hd := @truncate_vals_nth_eq _ vs2 vs2' i (Vbool true)
                 (Vword (s:=Uptr) (wrepr Uptr 0)) addr htr hi_t hnthc hv2.
    have hin : List.In (Some (true, sr)) (map fst srs).
    { have hnn : forall (T : Type) (l0 : seq T) n0 d0, ListDef.nth n0 l0 d0 = nth d0 l0 n0.
      { move=> T l0 n0 d0; elim: l0 n0 => [|a0 l0 ih0] [|n0] //=. }
      have h := @List.nth_In _ i (map fst srs) None (elimT ltP hi_map).
      by rewrite hnn hnthfst in h. }
    have hw := (proj1 (List.Forall_forall _ _) hfa) _ hin sr erefl.
    exists sr, addr; split=> //.
    - by rewrite htyx hx' hty' heval /eval_atype.
    - by rewrite /nth_value hltup hd. }
  apply: (xrutt_bind (RR := RR)).
  2: {
  move=> r1 r2 [args_bss [rets_bss [vs_src [m2' [vs_stack [henc1 [hvsrc [hstore [-> [-> hrel]]]]]]]]]].
  rewrite /= !bind_ret_l /upd_estate /= with_mem_same.
  apply: lxrutt_iresult => s1' hs1'.
  have hpos : forall i wi li, nth_aarr rets i = Some (aarr wi li) -> 0 <= arr_size wi li.
  { by move=> i wi li hn; have := alloc_extern_args_bound hcompat hout hn; lia. }
  have hpos0 : forall i wi li, nth_aarr rets i = Some (aarr wi li) -> 0 < arr_size wi li.
  { by move=> i wi li hn; have := alloc_extern_args_bound hcompat hout hn; lia. }
  have hpos'' : forall i w l' , nth_aarr rets i = Some (aarr w l') ->
      type_of_val (nth (Vbool true) vs1 i) = carr (arr_size w l') ->
      0 < csize_of (type_of_val (nth (Vbool true) vs1 i)).
  { move=> i w l' hn hty. rewrite hty /=. exact: hpos0 i w l' hn. }
  have [hvs0 hincl0 hinclr0 hclr0] := @alloc_extern_args_post table rmap vme m0 s1 s2 rets 0 args es rmap0 srs vs1 hvs hargs hsem1.
  have [hvalM hstM _] := @store_extern_rets_mem rets 0 (list_ltuple a) rets_bss (emem s2) m2' vs_stack vs_src (wrepr Uptr 0) hpos hvsrc hstore.
  (* the output pointers do not overlap any source-valid cell *)
  have hdisjS : forall i w l addr sr p, nth_aarr rets i = Some (aarr w l) ->
      wf_sub_region Slots Writable Align vme sr (type_of_val (nth (Vbool true) vs1 i)) ->
      sub_region_addr Addr vme sr = ok addr ->
      type_of_val (nth (Vbool true) vs1 i) = carr (arr_size w l) ->
      validw (emem s1) Aligned p U8 ->
      memory_model.disjoint_zrange addr (arr_size w l) p (wsize_size U8).
  { move=> i w l addr sr p hnth hwf ok_addr hty hvalid.
    have hp := hpos0 i w l hnth.
    have hpos' : 0 < csize_of (type_of_val (nth (Vbool true) vs1 i)).
    { rewrite hty /=. exact hp. }
    have hz := zbetween_sub_region_addr hwf_Slots.(wfsl_no_overflow) hwf hpos' ok_addr.
    rewrite hty /= in hz.
    apply (disjoint_zrange_incl_l hz).
    apply (vs_disjoint (valid_state := hvs) hwf.(wfr_slot) hvalid).
    - by apply (wf_sub_region_size_slot_gt0 hwf hpos').
    - by []. }
  set l := seq.pmap (fun '(bsr, ty) =>
        match bsr with
        | Some (true, sr) => Some (sr, ty)
        | _ => None
        end) (zip (map fst srs) (map type_of_val vs1)).
  have heqsize : size (map fst srs) = size (map type_of_val vs1).
  { by rewrite (size_map type_of_val vs1); exact: (Forall3_size haddr).1. }
  have hlin : forall sr ty, (sr, ty) \in l <->
      exists k, [/\ ty = type_of_val (nth (Vbool true) vs1 k) &
                    nth None (map fst srs) k = Some (true, sr)].
  { move=> sr ty.
    rewrite /l mem_pmap -(rwP mapP) /=.
    split.
    + move=> [[[[[|//] sr'] |//] ty'] hin [??]]; subst sr ty'.
      move: hin => /nthP -/(_ (None, cbool)).
      rewrite size1_zip heqsize // => -[k hk].
      rewrite (nth_zip _ _ _ heqsize) => -[hsr' <-].
      exists k; split=> //.
      rewrite (nth_map (Vbool true)) //.
      by move: hk; rewrite size_map.
    + move=> [k [-> hsr']].
      exists (Some (true, sr), type_of_val (nth (Vbool true) vs1 k)) => //.
      apply /(nthP (None, cbool)).
      exists k.
      * rewrite size1_zip -?heqsize //.
        apply (nth_not_default hsr' ltac:(discriminate)).
      rewrite (nth_zip _ _ _ heqsize) hsr' (nth_map (Vbool true)) //.
      move: heqsize; rewrite (size_map _ vs1) => <-.
      apply (nth_not_default hsr' ltac:(discriminate)). }
  have hvsM : valid_state pmap glob_size rsp rip Slots Addr Writable Align P table rmap0 vme m0
                (with_mem s1 (emem s1)) (with_mem s2 m2').
  { apply (valid_state_holed_rmap hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_disjoint) hwf_pmap hvs0
             (fun _ _ _ => erefl) hstM hvalM (l:=l)).
    + (* eq_mem_source *)
      move=> p hvalid1.
      rewrite (vs_eq_mem (valid_state := hvs0) hvalid1).
      have [_ _ hreadM] := @store_extern_rets_mem rets 0 (list_ltuple a) rets_bss (emem s2) m2' vs_stack vs_src p hpos hvsrc hstore.
      symmetry; apply: hreadM.
      move=> i w l' pi hnth hpi.
      have [sr [addr [hs hw hwf ha hty hv2 hnv]]] := key2 i w l' hnth.
      have e : pi = addr.
      { by move: hpi; rewrite add0n hnv /to_pointer /= truncate_word_u => -[<-]. }
      subst pi.
      exact: hdisjS i w l' addr sr p hnth hwf ha hty hvalid1.
    + apply List.Forall_forall => -[sr ty] /InP /hlin [k [-> hsr']].
      have hk : (k < size (map fst srs))%nat by exact: nth_not_default hsr' ltac:(discriminate).
      have [hwf' _] := Forall3_nth haddr None (Vbool true) (Vbool true) hk _ _ hsr'.
      split=> //.
      have hin : List.In (Some (true, sr)) (map fst srs).
      { have hnn : forall (T : Type) (l0 : seq T) n0 d0, ListDef.nth n0 l0 d0 = nth d0 l0 n0.
        { move=> T l0 n0 d0; elim: l0 n0 => [|a0 l0 ih0] [|n0] //=. }
        have h := @List.nth_In _ k (map fst srs) None (elimT ltP hk).
        by rewrite hnn hsr' in h. }
      exact: (proj1 (List.Forall_forall _ _) hfa) _ hin sr erefl.
    + move=> p hvalid1 hvalid2 hdisj'.
      have [_ _ hreadM] := @store_extern_rets_mem rets 0 (list_ltuple a) rets_bss (emem s2) m2' vs_stack vs_src p hpos hvsrc hstore.
      apply: hreadM.
      move=> i w l' pi hnth hpi.
      have [sr [addr [hs hw hwf ha hty hv2 hnv]]] := key2 i w l' hnth.
      have e : pi = addr.
      { by move: hpi; rewrite add0n hnv /to_pointer /= truncate_word_u => -[<-]. }
      subst pi.
      have hin : List.In (sr, type_of_val (nth (Vbool true) vs1 i)) l.
      { apply /InP /hlin. by exists i; split. }
      have hF := proj1 (List.Forall_forall _ _) hdisj' _ hin addr ha.
      have hF2 := hF (hpos'' i w l' hnth hty) ltac:(by []).
      rewrite hty in hF2; exact hF2.
    + apply List.Forall_forall => -[sr ty] /InP /hlin [k [_ hsr']].
      have hk : (k < size (map fst srs))%nat by exact: nth_not_default hsr' ltac:(discriminate).
      exact: (Forall2_nth hclr0 None (Vbool true) hk _ hsr'). }
  rewrite with_mem_same in hvsM.
  have hwr : Forall3 (wf_result vs1 vs2) (extern_rets_cc 0 rets) vs_src vs_stack.
  { refine (@store_extern_rets_wf rets 0 (list_ltuple a) rets_bss (emem s2) m2' vs_stack vs_src vs1 vs2 _ hvsrc hstore).
    move=> j w l' hn.
    have [sr [addr [_ _ _ _ hty hv2 hnv]]] := key2 j w l' hn.
    exists addr; split=> //; by rewrite add0n. }
  have [s2' [hs2' hvs'']] := @alloc_extern_resP table rmap0 vme m0 s1 (with_mem s2 m2') srs rets 0 rs rmap1 rs0 vs1 vs2 vs_src vs_stack s1' hvsM hres haddr hvarsz hwr hrel hs1'.
  have hvalw1 : validw (emem s1) =3 validw (emem s1') := write_lvals_validw hs1'.
  have hvalw2 : validw m2' =3 validw (emem s2') := write_lvals_validw hs2'.
  have hvalw2' : validw (emem s2) =3 validw (emem s2') :=
    fun al p ws => eq_trans (hvalM al p ws) (hvalw2 al p ws).
  exists s2'; first exact hs2'.
  split.
  + exact hvs''.
  + exact: (stack_stable_trans hstable (stack_stable_trans hstM (write_lvals_stack_stable hs2'))).
  + exact: (valid_state_extend_mem hwf_Slots hvs hext hvs'' hvalw1 hvalw2').
  + by move=> al p sz; rewrite (hvalw al p sz); exact: hvalw1 al p sz.
  + by move=> al p sz; rewrite (hvalw' al p sz); exact: hvalw2' al p sz.
  }
  rewrite /exec_syscall.
  apply: lxeutt_lrutt_translate_ext.
  change (lxeutt RR (exec_syscall_u (emem s1) (ExternFun name args rets) vs1)
                   (exec_syscall_s (emem s2) (ExternFun name args rets) vs2)).
  refine (exec_externfun_u_s (emem s1) (m2:=emem s2) (vs1:=vs1) hsup hcast _ _ _ _).
  - move=> bss henc1.
    have htr'' : truncate_vals (map eval_atype (map atype_to_reg args)) vs2 = ok vs2'.
      by rewrite -map_comp; exact htr.
    have hder := extern_args_match_truncate (rets:=rets) (args:=args) htyargs henc1 heqinmem htr''.
    by rewrite -hltup in hder.
  - move=> bss vs_src hsrc.
    apply: store_extern_rets_total.
    + exact: hsrc.
    + move=> i w l hnth.
      rewrite /nth_value add0n hltup.
      have [ty [honth heval]] := @extern_outputs_compat_nth_eval args rets i w l hcompat hnth.
      move: honth heval.
      case: ty => [| |ws' len'|ws'].
      * move=> honth heval; rewrite /eval_atype /= in heval; discriminate heval.
      * move=> honth heval; rewrite /eval_atype /= in heval; discriminate heval.
      * move=> honth heval.
        have hi : (i < size [seq eval_atype (atype_to_reg t) | t <- args])%nat.
          by rewrite size_map; apply: onth_size honth.
        have hnthc : nth (cword Uptr) [seq eval_atype (atype_to_reg t) | t <- args] i = cword Uptr.
          by apply: nth_eval_atype_to_reg honth.
        have [p hp] := @truncate_vals_nth_word [seq eval_atype (atype_to_reg t) | t <- args] vs2 vs2' i (Vword (s:=Uptr) (wrepr Uptr 0)) htr hi hnthc.
        exists p.
        by rewrite hp /to_pointer /= truncate_word_u.
      * move=> honth heval; rewrite /eval_atype /= in heval; discriminate heval.
    + move=> i w l p hnth hp z hz.
      have hii : extern_is_output rets (0 + i) = true := @nth_aarr_is_output rets i w l hnth.
      have [ty [honth heval]] := @extern_outputs_compat_nth_eval args rets i w l hcompat hnth.
      have [ws0 [len0 hty]] := @eval_atype_aarr_inv ty w l heval.
      subst ty.
      have hi : (i < size args)%nat := onth_size honth.
      have [sr [e2 hsrs]] := alloc_extern_args_onth_output_srs (k:=0) (i:=i) hargs hii honth.
      have hi_srs : (i < size srs)%nat := onth_size hsrs.
      have hnthsr : nth (None, Pconst 0) srs i = (Some (true, sr), e2).
      { have h := oseq.onth_nth srs i.
        rewrite hsrs (nth_map (None, Pconst 0)) // in h.
        by move: h => /Some_inj ->. }
      have hnthfst : nth None (map fst srs) i = Some (true, sr).
      { by rewrite (nth_map (None, Pconst 0)) // hnthsr. }
      have hi_map : (i < size (map fst srs))%nat by rewrite size_map.
      have [hwf haddr_eq] := Forall3_nth haddr None (Vbool true) (Vbool true) hi_map _ _ hnthfst.
      have [addr ok_addr] := wf_sub_region_sub_region_addr Addr hwf.
      have hv2 := haddr_eq addr ok_addr.
      have [x [hex htyx]] := Forall3_nth htypes None (Vbool true) (Pconst 0) hi_map _ _ hnthfst.
      have [ty' [e [x' [honth' honthe hex' hx' hbnd]]]] :=
        @check_extern_outputsP args es (seq.size args) hout i hi.
      have hty' : ty' = aarr ws0 len0.
      { by move: honth'; rewrite honth => /Some_inj ->. }
      have hies : (i < size es)%nat := onth_size honthe.
      have hnthe : e = nth (Pconst 0) es i.
      { have h := oseq.onth_nth es i.
        rewrite honthe (nth_map (Pconst 0)) // in h.
        exact: Some_inj h. }
      have hxx : Pvar x = Pvar x'.
      { by rewrite -hex -hnthe hex'. }
      have hxx' : x = x' by case: hxx.
      subst x'.
      have hcs : csize_of (type_of_val (nth (Vbool true) vs1 i)) = arr_size w l.
      { rewrite htyx hx' hty' heval /eval_atype /=. reflexivity. }
      have hi_t : (i < size [seq eval_atype (atype_to_reg t) | t <- args])%nat by rewrite size_map.
      have hnthc := @nth_eval_atype_to_reg args i ws0 len0 honth.
      have hd := @truncate_vals_nth_eq _ vs2 vs2' i (Vbool true)
                   (Vword (s:=Uptr) (wrepr Uptr 0)) addr htr hi_t hnthc hv2.
      have hp' : p = addr.
      { move: hp; rewrite /nth_value add0n hltup hd /to_pointer /= truncate_word_u.
        by move=> [<-]. }
      subst p.
      have hbd : 0 <= z /\ z + wsize_size U8 <= csize_of (type_of_val (nth (Vbool true) vs1 i)).
      { split; first by lia.
        by rewrite hcs /wsize_size /=; lia. }
      have hal : is_aligned_if Aligned (addr + wrepr Uptr z)%R U8.
      { by rewrite /is_aligned_if; exact: is_align8. }
      have hvw := validw_sub_region_addr_ofs hwf_Slots.(wfsl_no_overflow) hvs hwf ok_addr hbd hal.
      exact: hvw.
  - move=> i w l hnth.
    have hbd := @alloc_extern_args_bound args es rets i w l hcompat hout hnth.
    by split; lia.
  - have [_ _ hdj] := check_all_disjP hdisj.
    move=> i1 i2 p1 p2 w1 l1 w2 l2 hlt hp1 hp2 hn1 hn2.
    have [sr1 [a1 [hs1 hw1 hwf1 ha1 hty1 hv21 hnv1]]] := key2 i1 w1 l1 hn1.
    have [sr2 [a2 [hs2 hw2 hwf2 ha2 hty2 hv22 hnv2]]] := key2 i2 w2 l2 hn2.
    have e1 : p1 = a1 by move: hp1; rewrite hnv1 /to_pointer /= truncate_word_u => -[<-].
    have e2 : p2 = a2 by move: hp2; rewrite hnv2 /to_pointer /= truncate_word_u => -[<-].
    subst p1 p2.
    have hd12 := hdj i1 sr1 i2 true sr2 hs1 hs2 ltac:(by move=> e; rewrite e ltnn in hlt).
    have hz := disj_sub_regions_disjoint_zrange hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_disjoint) hwf1 ha1 hwf2 ha2 hd12 hw1.
    move: hz; rewrite hty1 hty2 /= => hz.
    exact (hz (proj1 (@alloc_extern_args_bound args es rets i1 w1 l1 hcompat hout hn1)) (proj1 (@alloc_extern_args_bound args es rets i2 w2 l2 hcompat hout hn2))).
Qed.

Lemma alloc_syscallP ii rmap rs o es rmap2 c table vme :
  alloc_syscall saparams pmap ii rmap rs o es = ok (rmap2, c) ->
  wequiv_rec P P' tt rip sa_spec
    (st_sa_pre table rmap vme)
    [:: MkI ii (Csyscall rs o es)] c
    (st_sa_pre (remove_binding_lvals table rs) rmap2 vme).
Proof using P'_globs hsaparams hwf_pmap hwf_Slots rndE_refl.
  rewrite /alloc_syscall => /add_iinfoP.
  case: o => [ws n | name args rets].
  { t_xrbindP=> /ZleP hlen0 /ZltP hlen.
  case: rs => // -[] // x [] //; case: es => // -[] // g [] //.
  t_xrbindP=> pg /get_regptrP hlg px /get_regptrP hlx srg
    /get_sub_regionP hsrg {}rmap2 hrmap2 <- <-.
  move=> s1 s2 [hvs hstable hext hvalw hvalw'].
  set vlen := with_var (gv g) (vxlen pmap).
  set i1 := MkI ii (saparams.(sap_immediate) _ _).
  set i2 := MkI ii (Csyscall _ _ _).
  rewrite -[X in isem_cmd_ P' _ X]cat1s (isem_cmd_cat P' rip _ _ s2).
  have hsem1 := sap_immediateP hsaparams P' rip s2 ii (x := vlen)
    (arr_size ws n) hwf_pmap.(wt_len).
  rewrite (esem_i_bodyP (c := [:: i1])); last by rewrite esem1; apply: hsem1.
  set s2' := with_vm s2 (evm s2).[vlen <- Vword (wrepr Uptr (arr_size ws n))].
  rewrite /= !bind_ret_r !bind_ret_l /sem_syscall.
  apply: lxrutt_bind_iresult => ves /=.
  t_xrbindP=> vg hgvarg <-.
  have hvs' : valid_state pmap glob_size rsp rip Slots Addr Writable Align P
      table rmap vme m0 s1 s2'.
  + apply: (valid_state_distinct_reg _ hvs).
    + exact: hwf_pmap.(len_neq_rip).
    + exact: hwf_pmap.(len_neq_rsp).
    + exact: hwf_pmap.(len_in_new).
    by move=> y p hly; exact: hwf_pmap.(len_neq_ptr) hly.
  have hwfg0 := wfr_wf (wf_rmap := hvs'.(vs_wf_region)) hsrg.
  have [addrg ok_addrg] := wf_sub_region_sub_region_addr Addr hwfg0.
  have hpg : (evm s2').[pg] = Vword addrg.
  + have [pk [hly hpk]] := wfr_ptr (wf_rmap := hvs'.(vs_wf_region)) hsrg.
    move: hly hpk; rewrite /get_local hlg => -[<-] hpk.
    exact: hpk _ ok_addrg.
  rewrite /isem_pexprs /= /get_gvar /= /get_var.
  rewrite hpg /=.
  rewrite Vm.setP_eq hwf_pmap.(wt_len) vm_truncate_val_eq //= bind_ret_l.
  rewrite /fexec_syscall /mk_fstate /=.
  rewrite !bind_bind.
  set RR := fun (r1 r2 : mem * values) =>
    exists ag bs a,
      [/\ to_arr (arr_size ws n) vg = ok ag
        , WArray.fill (arr_size ws n) bs = ok a
        , r1 = (emem s1, [:: Varr a])
        , fill_mem (emem s2) addrg bs = ok r2.1
        & r2.2 = [:: Vword addrg] ].
  apply: (xrutt_bind (RR := RR)).
  - rewrite /exec_syscall.
    apply/lxeutt_lrutt_translate_ext/exec_getrandom_u_s => //.
    move=> ag bs a /to_arrI ? hfill; subst vg.
    have hwfg : wf_sub_region Slots Writable Align vme srg
        (carr (arr_size ws n))
      by rewrite -(type_of_get_gvar_array hgvarg).
    exact: (fill_fill_mem hwf_Slots.(wfsl_no_overflow) hvs' hwfg ok_addrg
      hfill : exists m2', fill_mem (emem s2) addrg bs = ok m2').
  move=> r1 [m2 vs2] [ag [bs [a [/to_arrI hvgeq hfill -> hm2 /= ->]]]].
  rewrite bind_ret_l bind_ret_l /upd_estate /= with_mem_same.
  rewrite LetK LetK bind_ret_r.
  apply: core_logics.lxrutt_iresult => s1'' /write_varP [-> hdb h].
  have srg_vars : wf_vars_zone table.(vars) srg.(sr_zone).
  + exact: (wfr_vars_zone (wf_rmap := hvs'.(vs_wf_region)) hsrg).
  have [hwr hrmap2eq] := set_clearP hrmap2.
  have hincl : Incl rmap2 rmap.
  + by rewrite hrmap2eq; exact: Incl_set_clear_pure.
  have hwfst2 : wfr_STATUS rmap2 vme.
  + rewrite hrmap2eq /set_clear_pure /=.
    exact: wfr_STATUS_set_clear_status
      (wfr_wf (wf_rmap := hvs'.(vs_wf_region)))
      hwfg0 (wfr_status (wf_rmap := hvs'.(vs_wf_region))).
  have hvarss2 : wfr_VARS_STATUS table.(vars) rmap2.
  + rewrite hrmap2eq /set_clear_pure /=.
    exact: wfr_VARS_STATUS_set_clear_status
      (wfr_vars_zone (wf_rmap := hvs'.(vs_wf_region)))
      srg_vars (wfr_vars_status (wf_rmap := hvs'.(vs_wf_region))).
  have hvs2 := valid_state_Incl hincl hwfst2 hvarss2 hvs'.
  have hwfg : wf_sub_region Slots Writable Align vme srg (carr (arr_size ws n)).
  + move: hgvarg; rewrite hvgeq => hgvarg.
    by rewrite -(type_of_get_gvar_array hgvarg).
  have hvs2': valid_state pmap glob_size rsp rip Slots Addr Writable Align P
      table rmap2 vme m0 s1 (with_mem s2' m2).
  + case: (Z.nonpos_pos_cases (arr_size ws n)) => [hneg|hpos].
    + have hsize: size bs = 0%nat.
      + by have := WArray.fill_size hfill; clear -hneg; lia.
      by move: hm2; rewrite /fill_mem (size0nil hsize) /= => -[<-].
    rewrite -(with_mem_same s1).
    apply (valid_state_holed_rmap
            hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_disjoint) hwf_pmap
            (l:=[::(srg, carr (arr_size ws n))])
            hvs2 (fun _ _ _ => erefl) (fill_mem_stack_stable hm2)
            (fill_mem_validw_eq hm2)).
    + move=> p hvalidp.
      rewrite (fill_mem_disjoint hm2);
        first exact: (vs_eq_mem (valid_state := hvs2)).
      rewrite -(WArray.fill_size hfill) (Z2Nat.id _ (Z.lt_le_incl _ _ hpos)).
      apply (disjoint_zrange_incl_l
        (zbetween_sub_region_addr hwf_Slots.(wfsl_no_overflow) hwfg hpos
           ok_addrg)).
      apply (vs_disjoint (valid_state := hvs2) hwfg.(wfr_slot) hvalidp).
      + by apply (wf_sub_region_size_slot_gt0 hwfg hpos).
      by [].
    + by constructor; [split | constructor].
    + move=> p hvalid1 hvalid2 /List_Forall_inv [/(_ _ ok_addrg) hdisj _].
      rewrite (fill_mem_disjoint hm2) //.
      rewrite -(WArray.fill_size hfill) (Z2Nat.id _ (Z.lt_le_incl _ _ hpos)).
      by apply (hdisj hpos erefl).
    constructor; last by constructor.
    rewrite hrmap2eq.
    exact: (set_clear_pure_sub_region_cleared
      (wfr_wf (wf_rmap := hvs'.(vs_wf_region)))
      (wfr_status (wf_rmap := hvs'.(vs_wf_region))) hwfg).
  have /wf_locals /= hlocal := hlx.
  have /vm_truncate_valE [hty htreq] := h.
  have hwfgx : wf_sub_region Slots Writable Align vme srg (eval_atype (vtype x))
    by rewrite hty.
  eexists.
  + by apply write_var_eq_type;
      rewrite // (convertible_eval_atype hlocal.(wfr_rtype)).
  have hvsFINAL : valid_state pmap glob_size rsp rip Slots Addr Writable Align
      P (remove_binding table x) (set_move rmap2 x srg Valid) vme m0
      (with_vm s1 (evm s1).[x <- Varr a])
      (with_vm (with_mem s2' m2)
         (evm (with_mem s2' m2)).[px <- Vword addrg]).
  + apply: (valid_state_set_move_regptr hwf_pmap (status := Valid) hvs2'
        hwfgx ok_addrg I srg_vars I hlx h).
    rewrite htreq; split=> // off ofs w ok_ofs _ /= hget.
    move: ok_ofs; rewrite ok_addrg => -[<-].
    have hoff : 0 <= off < arr_size ws n :=
      get_val_byte_bound (v := Varr a) hget.
    move: hget; rewrite (WArray.fill_get8 hfill).
    move=> hread.
    have hsz : Z.of_nat (size bs) = arr_size ws n.
    + by rewrite -(WArray.fill_size hfill) Z2Nat.id.
    have hcond1 : ((0 <=? off) && (off <? arr_size ws n)) = true.
    + apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
    move: hread; rewrite hcond1 => -[<-].
    have hbsz : Z.of_nat (size bs) <= wbase Uptr
      by rewrite hsz; clear -hlen; lia.
    have hoffb : 0 <= off < wbase Uptr by clear -hoff hlen; lia.
    rewrite (fill_mem_read8_no_overflow hbsz hm2 hoffb).
    have hcond2 : ((0 <=? off) && (off <? Z.of_nat (size bs))) = true
      by rewrite hsz.
    by rewrite hcond2.
  split; first exact: hvsFINAL.
  + exact: stack_stable_trans hstable (fill_mem_stack_stable hm2).
  + apply: (valid_state_extend_mem hwf_Slots hvs hext hvsFINAL
      (fun _ _ _ => erefl) (fill_mem_validw_eq hm2)).
  + exact: hvalw.
  move=> al p sz.
  rewrite (hvalw' al p sz).
  rewrite /= in hm2 *.
  by rewrite (fill_mem_validw_eq hm2).
  }
  exact: alloc_syscall_externP.
Qed.

Lemma it_check_cP_aux : forall c1, Pc c1.
Proof using P'_globs hshparams hsaparams is_move_opP Halloc_fd hwf_pmap hwf_Slots hwf_sao rndE_refl.
  apply (cmd_rect (Pr:=Pi_r) (Pi:=Pi) (Pc:=Pc)) => //; subst Pi_r Pc Pi => /=.
  + move=> table1 rmap1 table2 rmap2 vme _ [<- <- <-] _.
    by apply wequiv_nil; exists vme.
  + move=> i1 c1 hi1 hc1 table1 rmap1 table3 rmap3 vme c_; t_xrbindP.
    move=> [[table2 rmap2] c2] hi [[tbl rmap]c] /= hc [?? <-] hwftable; subst tbl rmap.
    rewrite /= -cat1s.
    apply wequiv_cat with (st_sa_post table1 table2 rmap2 vme); first by apply hi1.
    have [hwftable' hsub] := alloc_i_invariant hi hwftable.
    apply st_sa_pre_post => // => vme2.
    by apply hc1.
  (* Assgn *)
  + move=> x tg ty e ii table1 rmap1 table2 rmap2 vm2 c2 h [hwf_vars hwf_varsz hwf_status].
    apply wequiv_assgn_esem => s1 s2 s1' [hvalid hstable hext hvalw hvalw'].
    rewrite /sem_assgn; t_xrbindP => v he v' htr hw.
    have := Hassgn_aux he htr hw hwf_pmap hwf_Slots h hvalid hext (stack_stable_wf_sao hstable hwf_sao).
    apply: it_check_cP_concl => //.
    by apply: write_lval_validw hw.
  (* Opn *)
  + move=> xs t o es ii table1 rmap1 table2 rmap2 vm2 c2 h [hwf_vars hwf_varsz hwf_status].
    apply wequiv_opn_esem => s1 s2 s1' [hvalid hstable hext hvalw hvalw'] hopn.
    have := Hopn_aux hopn hwf_pmap hwf_Slots h hvalid hext (stack_stable_wf_sao hstable hwf_sao).
    apply: it_check_cP_concl => //.
    apply: (esem_i_validw_stable_uprog (p:=P) (ev:= tt) (c:= (MkI ii (Copn xs t o es)))).
    by rewrite /= hopn.
  (* Syscall *)
  + move=> xs o es ii table1 rmap1 table2 rmap2 vme c2 h _.
    move: h; rewrite /=; t_xrbindP=> -[{}rmap2 {}c2] hsyscall [<- <- <-] {table2}.
    apply: (wequiv_weaken (P2 := st_sa_pre table1 rmap1 vme)
      (Q2 := st_sa_pre (remove_binding_lvals table1 xs) rmap2 vme)) => //.
    + by move=> s1 s2 hpre; exists vme.
    exact: alloc_syscallP hsyscall.
  (* If *)
  + move=> e c1 c2 ihc1 ihc2 ii table1 rmap1 table2 rmap2 vme c_; t_xrbindP.
    move=> e' he' [[table21 rmap21] c1'] hc1; t_xrbindP.
    move=> [[table22 rmap22] c2'] hc2 [???] hwftable; subst table2 rmap2 c_.
    apply wequiv_if.
    + move=> s1 s2 v [hvalid hstable hext hvalw hvalw'].
      rewrite /sem_cond; t_xrbindP => ve he /to_boolI ?; subst ve.
      have := alloc_eP hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_align) hwf_pmap hvalid he' he erefl.
      by rewrite -P'_globs => -[v' [->]]; rewrite /truncate_val /=; t_xrbindP => ? -> ->; eauto.
    have hwftablesub1 := alloc_is_invariant hc1 hwftable.
    have hwftablesub2 := alloc_is_invariant hc2 hwftable.
    have [hwftablem hsub] := wf_table_vars_merge hwftablesub1 hwftablesub2.
    case.
    + apply wequiv_weaken with (st_sa_pre table1 rmap1 vme) (st_sa_post table1 table21 rmap21 vme) => //.
      + move=> s1 s2; apply st_sa_post_incl => //.
        + by move=> ?; apply wfr_STATUS_merge.
        + by clear => /=; SvD.fsetdec.
        + by apply incl_table_merge_table_l.
        by apply /incl_Incl/incl_merge_l.
      by apply: ihc1.
    apply wequiv_weaken with (st_sa_pre table1 rmap1 vme) (st_sa_post table1 table22 rmap22 vme) => //.
    + move=> s1 s2; apply st_sa_post_incl => //.
      + by move=> ?; apply wfr_STATUS_merge.
      + by clear => /=; SvD.fsetdec.
      + by apply incl_table_merge_table_r.
      by apply/incl_Incl/incl_merge_r.
    by apply: ihc2.

  (* While *)
  + move=> al c1 e ii' c2 ihc1 ihc2 ii table1 rmap1 table3 rmap3 vme c_.
    set check_c2 := (X in loop2 _ X _ _ _).
    t_xrbindP => -[[{}table3 {}rmap3] [[e' c1'] c2']] hloop -[<- <- <-] {c_} hvarst1.
    have hcheck_c2:
     (forall table rmap table1 rmap1 table2 rmap2 e' c1' c2',
      check_c2 table rmap = ok ((table1, rmap1), (table2, rmap2), (e', c1', c2')) ->
      wf_table_vars table rmap ->
      (wf_table_vars table1 rmap1 /\ Sv.Subset table.(vars) table1.(vars)) /\
      (wf_table_vars table2 rmap2 /\ Sv.Subset table.(vars) table2.(vars))).
    + clear.
      move=> table rmap table1 rmap1 table2 rmap2 e' c1' c2'.
      rewrite /check_c2.
      t_xrbindP=> -[[table1' rmap1'] ?] hc1.
      t_xrbindP=> _ _ [[table2' rmap2'] ?] hc2 [<- <- <- <- _ _ _].
      move=> hvarst.
      have [hvarst1' hsubset1] := alloc_is_invariant hc1 hvarst.
      have [hvarst2 hsubset2] := alloc_is_invariant hc2 hvarst1'.
      do 2!split=> //.
      by clear -hsubset1 hsubset2; SvD.fsetdec.
    have [table2 [rmap2 [table4 [rmap4
      [hinclt2 [hvarst2 hsubset2] hinclr2 hdef2 hc2 hinclt4 hinclr4]]]]] :=
      loop2P hcheck_c2 hloop hvarst1.
    move: hc2; rewrite /check_c2.
    t_xrbindP=> -[[table2' rmap2'] c1''] hc1.
    t_xrbindP=> e1 he' [[table4' rmap4'] c2''] hc2 [???????].
    subst table2' rmap2' table4' rmap4' e' c1'' c2'.
    apply wkequiv_eq_pred => s1_0 s2_0 /[dup] hpre [hvs _ _ _ _].
    have hwft1 := hvs.(vs_wf_table).
    have [hvars2 hvarsz2 hvarss2] := hvarst2.
    have hwft2 := wf_table_incl hinclt2 hvars2 hwft1.
    have hwfst1 := hvs.(vs_wf_region).(wfr_status).
    have hwfst2 : wfr_STATUS rmap2 vme.
    + case: hdef2.
      + by move=> [-> _].
      by apply; apply hwft2.(wft_def).
    apply wequiv_weaken with
         (st_sa_post table1 table2 rmap2 vme) (st_sa_post table1 table3 rmap3 vme) => //.
    + by move=> s1 s2 [-> ->]; exists vme => //; apply: st_sa_pre_incl hpre.
    clear hpre.
    apply wequiv_while.
    + move=> s1 s2 v [vme' [hvalid hstable hext hvalw hvalw'] _].
      rewrite /sem_cond; t_xrbindP => ve he /to_boolI ?; subst ve.
      have := alloc_eP hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_align) hwf_pmap hvalid he' he erefl.
      by rewrite -P'_globs => -[v' [->]]; rewrite /truncate_val /=; t_xrbindP => ? -> ->; eauto.
    + apply st_sa_pre_post => // vme'.
      by apply: ihc1 hc1 hvarst2.
    have [hvarst3 hsubset3] := alloc_is_invariant hc1 hvarst2.
    move=> s1 s2 [vme' hpre heq].
    have := ihc2 _ _ _ _ _ _ hc2 hvarst3 _ _ hpre.
    apply xrutt_facts.xrutt_weaken => //.
    move=> s1' s2' [vme3 hpre3 heq3].
    have heq1 : vme =[vars table1] vme3.
    + by apply: (eq_onT heq); apply: eq_onI heq3; clear -hsubset2 hsubset3; SvD.fsetdec.
    exists vme3 => //.
    apply: st_sa_pre_incl (hpre3) => //; last by apply incl_Incl.
    case: hdef2.
    + move=> [-> _] r x.
      case: hvarst1 => [hvars1 hvarsz1 hvarss1].
      by apply: (wf_status_eq_on _ (hvarss1 _ _) (hwfst1 _ _)).
    case: hpre3 => hvs3 _ _ _ _.
    have hwft2' := wf_table_incl hinclt4 hvars2 hvs3.(vs_wf_table).
    apply; apply hwft2'.(wft_def).

  (* Call *)
  move=> rs fn args ii1 table0 rmap0 table2 rmap2 vme c.
  case hfd1: get_fundef => [fd1|] //=.
  t_xrbindP=> -[{}rmap2 i2] halloc <- <- <- {c}.
  move: halloc; rewrite /alloc_call /assert_check.
  t_xrbindP=> -[rmap1 es] hcargs.
  t_xrbindP=> -[{}rmap2 rs2] hcres ra_none /ZleP hsize hle /= <- <- hvarst.
  apply wkequiv_eq_pred => s1 s2 /[dup] hpre [hvs hstable hext hvalw hvalw'].
  pose Rv := fun vargs1 vargs2 =>
    [ /\ wf_args (emem s1) (emem s2) fn vargs1 vargs2,
         value_eq_or_in_mem_args (emem s2) fn vargs1 vargs2,
         Forall3
           (λ (bsr : option (bool * sub_region)) (varg1 varg2 : value),
              ∀ (b0 : bool) (sr : sub_region),
                bsr = Some (b0, sr)
                → wf_sub_region Slots Writable Align vme sr (type_of_val varg1)
                  ∧ ∀ addr : word Uptr,
                      sub_region_addr Addr vme sr = ok addr → varg2 = Vword addr)
           [seq i.1 | i <- es] vargs1 vargs2,
         List.Forall
           (λ bsr : option (bool * sub_region),
              ∀ (b0 : bool) (sr : sub_region),
                bsr = Some (b0, sr) → wf_vars_zone (vars table0) (sr_zone sr))
           [seq i.1 | i <- es] &
         List.Forall2
           (λ (bsr : option (bool * sub_region)) (_ : value),
              ∀ sr : sub_region, bsr = Some (true, sr) → sub_region_cleared rmap1 vme sr)
           [seq i.1 | i <- es] vargs1].
  have [fd2 halloc hfd2] := Halloc_fd hfd1.
  have hmax := alloc_fd_max_size_ge0 halloc.
  move: halloc hfd2; rewrite /alloc_fd.
  t_xrbindP=> {}fd2 _ <- hfd2.
  have halloc_ok: alloc_ok P' fn (emem s2).
  + rewrite /alloc_ok hfd2 => _ [<-] /=.
    have hsao := stack_stable_wf_sao hstable hwf_sao.
    split.
    + rewrite /allocatable_stack /sf_total_stack /=.
      case: is_RAnone ra_none => [//|_].
      move: hsao.(wf_sao_size); rewrite /enough_size /allocatable_stack.
      by lia.
    move=> _.
    have := hsao.(wf_sao_align).
    have /vs_top_stack -> := hvs.
    by apply is_align_m.

  apply wequiv_call_core_wa with sa_pre sa_post Rv => //.
  + move => _ _ vargs1 [-> ->] hvargs1.
    have [vargs2 [*]]:= alloc_call_argsP hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_disjoint)
      hwf_Slots.(wfsl_align) hwf_Slots.(wfsl_not_glob) hwf_pmap hvs hcargs hvargs1.
    by exists vargs2 => //; rewrite P'_globs.
  + move=> _ _ vargs1 vargs2 [-> ->] [hargs heqinmems haddr hvarsz hclear] {Rv}.
    split => //.
  + by move=> ???; apply: wequiv_fun_rec.
  (* after function call, we have [valid_state] for [rmap1] where all writable arguments
     have been cleared.
  *)
  move=> fs1 fs2 [m1 vres1] [m2 vres2] [] _ {}hext _ heqinmems _ []
    /= hext' hresults heqinmems' hunch hvalidws hvalidwt hstablet.
  move=> _ _ s1' [[-> ->] hmem1 hmem2 [_ _ haddr hvarsz hclear]]; rewrite /upd_estate => /= hs1'.
  rewrite -hmem1 -hmem2 in hext, heqinmems, hunch, hvalidws,  hvalidwt, hstablet => {hmem1 hmem2 Rv}.
  set vargs1 := fvals fs1.
  have hvs': valid_state pmap glob_size rsp rip Slots Addr Writable Align P table0 rmap1 vme m0 (with_mem s1 m1) (with_mem s2 m2).
  + have [hcargsx _] := alloc_call_argsE hcargs.
    set l :=
      seq.pmap (fun '(bsr, ty) =>
        match bsr with
        | Some (true, sr) => Some (sub_region_at_ofs sr (Sconst 0) (Sconst (csize_of ty)), ty)
        | _               => None
        end) (zip (map fst es) (map type_of_val vargs1)).
    have hlin: forall sr ty, (sr, ty) \in l <->
      exists k sr', [/\ ty = type_of_val (nth (Vbool true) vargs1 k),
                        nth None (map fst es) k = Some (true, sr') &
                        sr = sub_region_at_ofs sr' (Sconst 0) (Sconst (csize_of ty))].
    + move=> sr ty.
      rewrite /l mem_pmap -(rwP mapP) /=.
      have heqsize: size (map fst es) = size (map type_of_val vargs1).
      + rewrite 2!size_map.
        have [_ <-] := size_fmapM2 hcargsx.
        by have [? _] := Forall3_size heqinmems.
      split.
      + move=> [[[[[|//] sr']|//] ty'] hin [??]]; subst sr ty'.
        move: hin.
        move=> /nthP -/(_ (None, cbool)).
        rewrite size1_zip heqsize // => -[k hk].
        rewrite (nth_zip _ _ _ heqsize) => -[hsr' <-].
        exists k, sr'; split=> //.
        rewrite (nth_map (Vbool true)) //.
        by move: hk; rewrite size_map.
      move=> [k [sr' [-> hsr' ->]]].
      exists (Some (true, sr'), type_of_val (nth (Vbool true) vargs1 k)) => //.
      apply /(nthP (None, cbool)).
      exists k.
      + rewrite size1_zip -?heqsize //.
        apply (nth_not_default hsr' ltac:(discriminate)).
      rewrite (nth_zip _ _ _ heqsize) hsr' (nth_map (Vbool true)) //.
      move: heqsize; rewrite (size_map _ vargs1) => <-.
      apply (nth_not_default hsr' ltac:(discriminate)).

    have hwfsr0 := hvs.(vs_wf_region).(wfr_wf).
    have hwfst0 := hvs.(vs_wf_region).(wfr_status).
    have hwfst1 := alloc_call_args_aux_wfr_STATUS hwfsr0 hwfst0 hcargsx.
    have hvarsz0 := hvs.(vs_wf_region).(wfr_vars_zone).
    have hvarss0 := hvs.(vs_wf_region).(wfr_vars_status).
    have hvarss1 := wfr_VARS_STATUS_alloc_call_args_aux hcargsx hvarsz0 hvarss0.
    have hvs' := valid_state_incl (alloc_call_args_aux_incl hcargsx) hwfst1 hvarss1 hvs.
    have ok_0: sem_sexpr vme (Sconst 0) >>= to_int = ok 0.
    + by [].
    have hbound: forall i, 0 <= 0 /\ 0 + size_val (nth (Vbool true) vargs1 i) <= size_val (nth (Vbool true) vargs1 i).
    + by move=> ?; lia.
    apply (valid_state_holed_rmap hwf_Slots.(wfsl_no_overflow) hwf_Slots.(wfsl_disjoint) hwf_pmap hvs'
              hvalidws hstablet hvalidwt hext'.(em_read_old8) (l:=l)).
    + apply List.Forall_forall => -[sr ty] /InP.
      rewrite hlin => -[k [sr' [-> hsr' ->]]] /=.
      split.
      + have [hwf' _] := Forall3_nth haddr None (Vbool true) (Vbool true) (nth_not_default hsr' ltac:(discriminate)) _ _ hsr'.
        by apply (sub_region_at_ofs_wf hwf' ok_0 (hbound _)).
      by apply (Forall_nth (alloc_call_args_aux_writable hcargsx) None (nth_not_default hsr' ltac:(discriminate)) _ hsr').
    + move=> p hvalid1 hvalid2 hdisj'.
      symmetry; apply hunch => //.
      apply (nth_Forall3 None (Vbool true) (Vbool true)).
      + by rewrite size_map; have [? _] := Forall3_size heqinmems.
      + by rewrite size_map; have [_ ?] := Forall3_size heqinmems.
      rewrite size_map.
      move=> i hi p2; rewrite (nth_map None) //; apply: obindP => pi hpi [hw] hp2.
      have [sr hsr] := Forall2_nth (alloc_call_args_aux_not_None hcargsx) None None hi _ hpi.
      rewrite hw in hsr.
      have [hwf' haddr'] := Forall3_nth haddr None (Vbool true) (Vbool true) (nth_not_default hsr ltac:(discriminate)) _ _ hsr.
      have [addr ok_addr] := wf_sub_region_sub_region_addr Addr hwf'.
      move: haddr' => /(_ _ ok_addr).
      rewrite hp2 => -[?]; subst p2.
      have {}hw := Forall_nth (alloc_call_args_aux_writable hcargsx) None (nth_not_default hsr ltac:(discriminate)) _ hsr.
      have /List.Forall_forall -/(_ (sub_region_at_ofs sr (Sconst 0) (Sconst (size_val (nth (Vbool true) vargs1 i))), type_of_val (nth (Vbool true) vargs1 i))) := hdisj'.
      apply.
      + apply /InP /hlin.
        by exists i, sr.
      rewrite (sub_region_addr_offset hwf' ok_0 (hbound _) ok_addr).
      by rewrite wrepr0 GRing.addr0.
    apply List.Forall_forall => -[sr ty] /InP /hlin [i [sr' [-> hsr' ->]]].
    have hcleared := Forall2_nth hclear None (Vbool true) (nth_not_default hsr' ltac:(discriminate)) _ hsr'.
    have [hwf' _] := Forall3_nth haddr None (Vbool true) (Vbool true) (nth_not_default hsr' ltac:(discriminate)) _ _ hsr'.
    by apply (sub_region_cleared_sub_region_at_ofs hwf' ok_0 (hbound _) hcleared).
  (* writing of the returned values *)
  have [s2' [hs2' hvs'']] :=
    alloc_call_resP hwf_pmap hvs' hcres haddr hvarsz hresults heqinmems' hs1'.

  rewrite P'_globs; exists s2'=> //.
  have hvalw1 : validw m1 =3 validw (emem s1').
  + by apply: write_lvals_validw hs1'.
  have hvalw2 : validw m2 =3 validw (emem s2').
  + by apply: write_lvals_validw hs2'.
  exists vme => //; split => //.
  + case: hpre => _ hstable1 _ _ _.
    apply (stack_stable_trans hstable1).
    apply (stack_stable_trans hstablet).
    by apply (write_lvals_stack_stable hs2').
  apply: (valid_state_extend_mem hwf_Slots hvs' _ hvs'') => //=.
  + by move=> ???; rewrite hvalw hvalidws hvalw1.
  by move=> ???; rewrite hvalw' hvalidwt hvalw2.
Qed.

End CMD.

Lemma it_check_cP fn : wiequiv_f P P' tt rip (rpreF (eS:=sa_spec)) fn fn (rpostF (eS:=sa_spec)).
Proof using no_overflow_glob_size hmap P'_globs hshparams hsaparams is_move_opP Halloc_fd rip_rsp_neq rndE_refl.
  apply wequiv_fun_ind => {}fn _ [m1 vargs1] [m2 vargs2] [<- hext hargs heqinmem_args hok] fd hfd.
  have [fd2 halloc hfd2] := Halloc_fd hfd.
  exists fd2 => //.

  move: halloc; rewrite /alloc_fd /alloc_fd_aux /=.
  t_xrbindP=> fd2' stack hlayout [[locals1 rmap1] vnew1] hlocal_map.
  t_xrbindP=> -[[[vnew2 locals2] rmap2] alloc_params] hparams.
  t_xrbindP=> /ZleP hextra /ZleP hmax.
  move=> [[table3 rmap3] c] halloc.
  t_xrbindP=> res hcresults ??; subst fd2 fd2' => /=.
  rewrite /initialize_funcall => s1; t_xrbindP => /=.
  move=> vargs1' hvargs1' _ [<-] hs1.

  (* truncate_val of args *)
  have [vargs2' [hvargs2' heqinmem_args']] :=
    mapM2_truncate_val_value_eq_or_in_mem hvargs1' heqinmem_args.
  have hargs' := mapM2_truncate_val_wf_args hvargs1' hvargs2' hargs.
  have heqinmem_args1 := mapM2_dc_truncate_value_uincl hvargs1'.
  have hptreq := mapM2_truncate_val_ptr_eq heqinmem_args hvargs2'.

  (* init_state *)
  have [m2' halloc_stk]: exists m2',
    alloc_stack m2 (sao_align (local_alloc fn)) (sao_size (local_alloc fn)) (sao_ioff (local_alloc fn))
                   (sao_extra_size (local_alloc fn)) = ok m2'.
  + apply Memory.alloc_stack_complete.
    have [h1 h2 _] := init_stack_layoutP hlayout.
    apply /and4P; split.
    1-3: by apply/ZleP.
    move: hok; rewrite /alloc_ok => /(_ _ hfd2) /=; rewrite /allocatable_stack /sf_total_stack /= => -[hallocatable hal].
    move: hmax; rewrite /sao_frame_size.
    case: is_RAnone hal hallocatable => [_|-> //] hallocatable hmax; last by apply /ZleP; lia.
    case: is_align; last by apply /ZleP; lia.
    apply /ZleP.
    have := round_ws_range (sao_align (local_alloc fn)) (sao_size (local_alloc fn) + sao_extra_size (local_alloc fn)).
    by lia.
  have hass := Memory.alloc_stackP halloc_stk.
  set fex := {| sf_align := _ |} in hfd2.
  set rsp := top_stack m2'.
  set vrsp' := {| vtype := spointer; vname := P'.(p_extra).(sp_rsp); |}.
  set vrip' := {| vtype := spointer; vname := P'.(p_extra).(sp_rip); |}.

  have hinit:
    init_stk_state fex (p_extra P') rip {| emem := m2; evm := Vm.init |} =
    ok
      {|
        emem := m2';
        evm := Vm.init
          .[ vrsp' <- Vword rsp]
          .[ vrip' <- Vword rip];
      |}.
  + by rewrite /init_stk_state halloc_stk /= write_var_eq_type //= write_var_eq_type.
  have hover := ass_no_overflow hass.
  have hargs'' := alloc_stack_spec_wf_args hargs' hass.
  have heqinmem_args'' := alloc_stack_spec_value_eq_or_in_mem heqinmem_args' hass.
  have hext' := alloc_stack_spec_extend_mem hext hass.

  have hdisj_glob_locals:
    disjoint_zrange rip glob_size rsp (sao_size (local_alloc fn)).
  + move=> hlt1 hlt2.
    apply disjoint_zrange_sym.
    apply disjoint_zrange_U8 => //.
    move=> k hk.
    have hb: between rip glob_size (rip + wrepr _ k)%R U8.
    + apply: between_byte hk => //.
      by apply zbetween_refl.
    (* TODO: use disjoint_zrange in ass_fresh? *)
    have /hass.(ass_fresh) hfresh: validw m2 Aligned (rip + wrepr _ k)%R U8.
    + apply hext.(em_valid).
      by rewrite hb orbT.
    apply disjoint_zrange_sym.
    split=> //.
    by apply: (no_overflow_incl hb).
  have hdisj_locals_params:
    Forall3 (fun opi varg1 varg2 => forall pi, opi = Some pi ->
      forall (p:pointer), varg2 = Vword p ->
      disjoint_zrange rsp (local_alloc fn).(sao_size) p (size_val varg1))
    (sao_params (local_alloc fn)) vargs1' vargs2'.
  + apply (nth_Forall3 None (Vbool true) (Vbool true)).
    + by have [? _] := Forall3_size heqinmem_args'.
    + by have [_ ?] := Forall3_size heqinmem_args'.
    move=> i hi pi hpi p hp hlt hpos.
    move: (hargs' i); rewrite /wf_arg.
    rewrite (nth_map None) // hpi /=.
    rewrite hp => -[_ [[<-] hargp]].
    apply disjoint_zrange_U8 => //.
    + by apply hargp.(wap_no_overflow).
    move=> k hk.
    have hb: between p (size_val (nth (Vbool true) vargs1' i)) (p + wrepr _ k) U8.
    + apply: between_byte hk.
      + by apply hargp.(wap_no_overflow).
      by apply zbetween_refl.
    have hfresh := hass.(ass_fresh) (hargp.(wap_valid) hb).
    apply disjoint_zrange_sym.
    split=> //.
    by apply: no_overflow_incl hb hargp.(wap_no_overflow).

  have hsub := write_vars_subtype (init_params_aarr hparams) hs1. (* 'backported' from write_vars of args *)
  set vxlen := (fresh_reg _ _ _) in halloc.
  have /= hvs := init_stk_state_valid_state hlayout hover
    hargs' hsub hlocal_map hparams hext hass refl_equal rip_rsp_neq.
  have hpmap := init_params_wf_pmap hlayout rsp vargs1' vargs2' hlocal_map hparams.
  have hslots := Hwf_Slots hlayout hover hdisj_glob_locals hext.(em_align)
    hass.(ass_align_stk) hargs' hsub hparams hdisj_locals_params.

  (* write_vars of args *)
  have [s2 hs2 hvs'] := valid_state_init_params hlayout heqinmem_args'' hlocal_map hparams hvs hs1.
  have hext'': extend_mem (emem s1) (emem s2) rip global_data.
  + have /= <- := write_vars_memP hs1.
    by have /= <- := write_vars_memP hs2.

  have hsao: wf_sao rsp (emem s2) (local_alloc fn).
  + have /= <- := write_vars_memP hs2.
    split.
    + rewrite /enough_size /allocatable_stack.
      split; first by lia.
      rewrite /top_stack hass.(ass_frames) /= hass.(ass_limit).
      move: hok; rewrite /alloc_ok => /(_ _ hfd2) /= []; rewrite /allocatable_stack /sf_total_stack /=.
      have hsize := init_stack_layout_size_ge0 hlayout.
      assert (hge := wunsigned_range (stack_limit m2)).
      have hpos := wsize_size_pos (sao_align (local_alloc fn)).
      move: hmax; rewrite /sao_frame_size.
      case: is_RAnone.
      + move=> hmax hok _.
        have hbound: 0 <= sao_size (local_alloc fn) + sao_extra_size (local_alloc fn)
                  /\ sao_size (local_alloc fn) + sao_extra_size (local_alloc fn) <= wunsigned (top_stack m2).
        + by lia.
        have := @top_stack_after_alloc_bounded _ _ (local_alloc fn).(sao_align) _ hbound.
        by lia.
      move=> hmax hok1 hok2.
      rewrite (top_stack_after_aligned_alloc _ (hok2 _)) //.
      rewrite wunsigned_add; first by lia.
      split; first by lia.
      assert (hrange := wunsigned_range (top_stack m2)).
      have [? _] := round_ws_range (sao_align (local_alloc fn)) (sao_size (local_alloc fn) + sao_extra_size (local_alloc fn)).
      by lia.
   by apply hass.(ass_align_stk).
  exists s2; first by rewrite hvargs2' /= hinit.
  move: hvs'.
  set pmap := (X in valid_state X).
  set rsp1 := (X in valid_state _ _ X).
  set Slots1 := (X in valid_state _ _ _ _ X).
  set Addr1 := (X in valid_state _ _ _ _ _ X).
  set Writ1 := (X in valid_state _ _ _ _ _ _ X).
  set Alig1 := (X in valid_state _ _ _ _ _ _ _ X).
  exists (st_sa_pre pmap rsp1 Slots1 Addr1 Writ1 Alig1 m2 (emem s2) (emem s1) (emem s2) empty_table rmap2 Vm.init).
  exists (st_sa_post pmap rsp1 Slots1 Addr1 Writ1 Alig1 m2 (emem s2) (emem s1) (emem s2) empty_table table3 rmap3 Vm.init).
  split => //.
  (* execution of the body *)
  + apply: it_check_cP_aux => //.
    + exact hsao.
    + exact halloc.
    by apply: valid_state_wf_table_vars hvs'.
  move=> s1' s2' fr1 [vme] [hvs''' hstable hext''' hvalw hvalw'] _.
  rewrite /finalize_funcall; t_xrbindP => vres1 hvres1 vres1' hvres1' <- {fr1} /=.
  (* get_var of results *)
  have harr: List.Forall2 (fun osr (x : var_i) => osr <> None -> is_aarr (vtype x)) (map fst alloc_params) (f_params fd).
  + by apply: (Forall2_trans _ (init_params_alloc_params_not_None hparams) (init_params_aarr hparams)); auto.
  have hsub' := write_vars_subtype harr hs1.
  have haddr := init_params_alloc_params rsp hargs'' heqinmem_args'' hparams vme.
  have [vres2 [hvres2 hresults heqinmem_res]] :=
    check_resultsP hpmap hvs''' hsub' haddr hcresults hvres1.
  rewrite hvres2 /=.
  (* truncate_val of results *)
  have [vres2' [hvres2' heqinmem_res']] :=
    mapM2_truncate_val_value_eq_or_in_mem hvres1' heqinmem_res.
  have hresults' := mapM2_truncate_val_wf_results hvres1' hvres2' heqinmem_res hresults.
  have hnnone: List.Forall (fun oi => forall i, oi = Some i -> nth None (sao_params (local_alloc fn)) i <> None)
                           (sao_return (local_alloc fn)).
  + apply: List.Forall_impl (check_results_alloc_params_not_None hcresults).
    move=> oi hnnone i ?; subst oi.
    move: hnnone => /(_ _ refl_equal).
    case hsr: nth => [sr|//] _.
    apply (Forall2_nth (init_params_alloc_params_not_None hparams) None None (nth_not_default hsr ltac:(discriminate))).
    by rewrite hsr.
  have [/esym hsize _] := Forall3_size heqinmem_args.
  have hresults'' :=
    value_uincl_wf_results hsize heqinmem_args1 hptreq hnnone hresults'.
  rewrite hvres2' /=.
  (* finalize *)
  have hfss := Memory.free_stackP (emem s2').
  have hvalideq1: validw m1 =3 validw (emem s1').
  + by have /= -> := write_vars_memP hs1.
  have hvalideq2: validw m2 =3 validw (free_stack (emem s2')).
  + apply: (alloc_free_validw_stable hass _ _ hfss);
    by have /= -> := write_vars_memP hs2.
  have heqinmem_res'' :=
    free_stack_spec_value_eq_or_in_mem hargs hvalideq2 hfss hnnone hresults'' heqinmem_res'.
  eexists; first reflexivity.
  split => //=.
  + apply (free_stack_spec_extend_mem hext''' hfss).
    move=> p.
    rewrite -hvalideq1 -hvalideq2.
    by apply hext.(em_valid).
  + rewrite /mem_unchanged_params.
    move=> p hvalid1 hvalid2 hdisjp.
    rewrite -hfss.(fss_read_old8) -?hvalideq2 //.
    have /vs_unchanged := hvs'''; apply => //.
    + by rewrite -hvalideq1.
    apply (disjoint_from_writable_params_all_slots hlayout hover hargs'' hsub hparams).
    + by apply (value_uincl_disjoint_from_writable_params heqinmem_args1 hptreq hdisjp).
    have ? := hass.(ass_fresh) hvalid1.
    split.
    + by apply hover.
    + apply is_align_no_overflow.
      by apply is_align8.
    by apply or_comm.
  rewrite /finalize_stk_mem.
  apply: (alloc_free_stack_stable hass _ hfss).
  apply: stack_stable_trans hstable.
  rewrite (write_vars_lvals _ [::]) in hs2.
  apply: write_lvals_stack_stable hs2.
Qed.

End IT.

End PROC.

End INIT.

Section HSAPARAMS.

Context
  {wsw : WithSubWord}
  {dc : DirectCall}
  {asm_op : Type}
  {ep : EstateParams}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op}
  {LC : LoopCounter}
  (shparams : slh_lowering.sh_params)
  (hshparams : slh_lowering_proof.h_sh_params shparams)
  (saparams : stack_alloc_params)
  (hsaparams : h_stack_alloc_params saparams).

Context
  (is_move_op : asm_op_t -> bool)
  (fresh_var_ident  : v_kind -> Uint63.int -> string -> atype -> Ident.ident)
  (pp_sr : sub_region -> pp_error).

Context
  (is_move_opP :
    forall op vx v,
      is_move_op op ->
      exec_sopn (Oasm op) [:: vx ] = ok v ->
      values_uincl v [:: vx ]).

Lemma get_alloc_fd p p_extra mglob oracle fds1 fds2 :
  map_cfprog_name (alloc_fd shparams saparams is_move_op fresh_var_ident pp_sr p p_extra mglob oracle) fds1 = ok fds2 ->
  forall fn fd1,
  get_fundef fds1 fn = Some fd1 ->
  exists2 fd2, alloc_fd shparams saparams is_move_op fresh_var_ident pp_sr p p_extra mglob oracle fn fd1 = ok fd2 &
               get_fundef fds2 fn = Some fd2.
Proof.
  move=> hmap fn fd1.
  by apply: get_map_cfprog_name_gen hmap.
Qed.

(* Here are informal descriptions of the predicates used in the theorem.

   - extend_mem m1 m2 rip data: [m2] is a memory that contains at least [m1]
       and (disjointly) data [data] at address [rip];

   - wf_args: [m2] also contains (disjointly) memory slots for reg ptr
       arguments; writable reg ptr arguments point to memory zones disjoint
       from any zone pointed to by another reg ptr;

   - value_eq_or_in_mem: link between the values taken as arguments in the source
       and the target (if the argument is not a reg ptr, it is just equality;
       if the argument is a reg ptr, the array in the source can be read in
       memory in the target);

   - alloc_ok: the call is possible in the target (there is enough space in the
       stack, and the top of the stack is aligned if the callee is not an export function);

   - wf_results: a returned reg ptr in the target corresponds to one of the
       arguments (as specified in [sao_return]);

   - value_eq_or_in_mem: link between the values returned in the source
       and the target (if the result is not a reg ptr, it is just equality;
       if the result is a reg ptr, the array in the source can be read in
       memory in the target);

   - mem_unchanged_params: the function call does not modify the stack region,
      except for the regions pointed to by the writable [reg ptr]s given as arguments.
*)
Section IT.

Context
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {rE : EventRels E0}
  {rndE : with_RndEvent E0}
  {eE : with_ExtEvent E0}
  {rndE_refl : RndRels_refl rE}.

Theorem it_alloc_progP nrip nrsp data oracle_g oracle (P: uprog) (SP: sprog) fn :
  alloc_prog shparams saparams is_move_op fresh_var_ident pp_sr nrip nrsp data oracle_g oracle P = ok SP ->
  forall ev rip,
  wiequiv_f P SP ev rip
    (fun fn1 fn2 fs1 fs2 =>
      [/\ extend_mem (fmem fs1) (fmem fs2) rip data
        , wf_args (Z.of_nat (size data)) rip (fmem fs1) (fmem fs2)
                  (map (omap pp_writable) (oracle fn).(sao_params))
                  (map (oapp pp_align U8) (oracle fn).(sao_params))
                  (fvals fs1) (fvals fs2)
        , Forall3 (value_eq_or_in_mem (fmem fs2)) (oracle fn).(sao_params) (fvals fs1) (fvals fs2)
        & alloc_ok SP fn (fmem fs2) ])
     fn fn
    (fun fn _ fs1 fs2 fr1 fr2 =>
        [/\ extend_mem (fmem fr1) (fmem fr2) rip data
          , Forall3 (wf_result (fvals fs1) (fvals fs2)) (oracle fn).(sao_return) (fvals fr1) (fvals fr2)
          , Forall3 (value_eq_or_in_mem (fmem fr2)) (oracle fn).(sao_return) (fvals fr1) (fvals fr2)
          & mem_unchanged_params (fmem fs1) (fmem fs2) (fmem fr2)
              (map (omap pp_writable) (oracle fn).(sao_params)) (fvals fs1) (fvals fs2)]).
Proof using hshparams hsaparams is_move_opP rndE_refl.
  move=> hprog ev rip fs1 fs2 [hext hargs heqinmems halloc].
  move: hprog; rewrite /alloc_prog.
  t_xrbindP=> mglob hmap /eqP hneq.
  t_xrbindP=> fds hfds.
  set P' := {| p_funcs := _ |} => ?; subst SP.
  have hpre : sa_pre data rip P' oracle fn fn fs1 fs2 by done.
  have := [elaborate
   it_check_cP
      hext.(em_no_overflow)
      hmap
      (P':=P')
      refl_equal
      hshparams
      hsaparams
      is_move_opP
      (get_alloc_fd hfds)
      hneq
      (fn := fn)
      hpre].
  case: ev.
  by apply xrutt_facts.xrutt_weaken => // ?? [].
Qed.

End IT.

Lemma alloc_prog_get_fundef nrip nrsp data oracle_g oracle (P: uprog) (SP: sprog) :
  alloc_prog shparams saparams is_move_op fresh_var_ident pp_sr nrip nrsp data oracle_g oracle P = ok SP →
  exists2 mglob,
    init_map oracle_g data (p_globs P) = ok mglob &
    ∀ fn fd,
    get_fundef (p_funcs P) fn = Some fd →
    exists2 fd',
      alloc_fd shparams saparams is_move_op fresh_var_ident pp_sr P
        {| sp_rsp := nrsp ; sp_rip := nrip ; sp_globs := data ; sp_glob_names := oracle_g |} mglob oracle fn fd = ok fd' &
      get_fundef (p_funcs SP) fn = Some fd'.
Proof.
  rewrite /alloc_prog; t_xrbindP => mglob -> _ fds ok_fds <- {SP} /=.
  exists mglob; first reflexivity.
  exact: get_alloc_fd.
Qed.

Remark alloc_prog_sp_globs nrip nrsp data oracle_g oracle (P: uprog) (SP: sprog) :
  alloc_prog shparams saparams is_move_op fresh_var_ident pp_sr nrip nrsp data oracle_g oracle P = ok SP →
  sp_globs (p_extra SP) = data.
Proof.
  by rewrite /alloc_prog; t_xrbindP => ???? _ <-.
Qed.

End HSAPARAMS.
