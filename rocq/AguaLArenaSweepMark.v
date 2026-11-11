(** The deferred-entry branch of the complete sweep invariant: mark its
    current live node, extend the exact ranges, and retain all earlier paths. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowMarks AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowthReads AguaLArenaGrowthValues
  AguaLArenaReinsertInvariant AguaLArenaSweepInvariant AguaLArenaSweepPaths AguaLArenaSweepMarkRanges AguaLArenaSweepMarkSlots.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowMarks
  AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowthReads AguaLArenaGrowthValues AguaLArenaReinsertInvariant
  AguaLArenaSweepInvariant AguaLArenaSweepPaths AguaLArenaSweepMarkRanges AguaLArenaSweepMarkSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepMark.
Local Opaque U W add mul sub.
Theorem top_mark a ob n oldn bt c KP hs m0 m cursor i ranges x : RawLayout a ob n m0 ->
  U bt+U c+1<halfModulus -> U oldn<=U n -> U i+1=U cursor ->
  TopInv a ob n oldn bt c KP hs m0 m cursor ranges -> U x<U c ->
  upRead m a ob i=nodeWord bt x -> KP x (sweepKey a ob i m) ->
  TopInv a ob n oldn bt c KP hs m0
    (set64 m a (rawAddress ob i) (add (nodeWord bt x) markWord)) i (addMark oldn i ranges).
Proof.
  intros Layout Bound Upper Step [Frame H0 H1 Below Above Nodes Cursor AEnd ABound BEnd BBound] X Source Key.
  pose proof (raw_layout_frame a ob n m0 m Frame Layout) as Current.
  assert (I:U i<U n) by lia; assert (OldI:U i<U oldn) by lia.
  assert (A:rangeA1 ranges=W 0 \/ U i<U (rangeA1 ranges)) by (destruct AEnd; [left; assumption|right; lia]).
  assert (B:rangeB1 ranges=W 0 \/ U i<U (rangeB1 ranges)) by (destruct BEnd; [left; assumption|right; lia]).
  destruct (add_mark_ends oldn i ranges OldI A ABound B BBound) as [NewA [NewAB [NewB NewBB]]].
  constructor; try assumption.
  - apply growth_frame_write; exact Frame.
  - rewrite raw_header_set_value with (n:=n) by (assumption || (rewrite zero_unsigned; lia)); exact H0.
  - rewrite raw_header_set_value with (n:=n) by (assumption || (rewrite one_unsigned; lia)); exact H1.
  - intros j J; assert (Inside:U j<U n) by lia.
    assert (Different:i<>j) by (intro Same; subst j; lia).
    rewrite (raw_value_set_value a ob n m i j _ Current I Inside),
      (raw_key_set_value a ob n m i j _ Current I Inside),(proj2 (eqb_false i j) Different).
    apply Below; lia.
  - intros j Lower J; destruct (Z.eq_dec (U j) (U i)) as [Here|Else].
    + apply U_injective in Here; subst j; apply marked_source_slot with n; assumption.
    + assert (Different:i<>j) by (intro Same; subst j; contradiction).
      unfold RawSlotOK; rewrite (raw_value_set_value a ob n m i j _ Current I J),
        (raw_key_set_value a ob n m i j _ Current I J),(proj2 (eqb_false i j) Different).
      apply mark_slot_widen; [exact Lower|apply Above; lia].
  - intros y Y; destruct (Nodes y Y) as [[j [Before At]]|[[j [J Marked]]|Found]].
    + destruct (Z.lt_ge_cases (U j) (U i)) as [BeforeI|AtI].
      * left; exists j; split; [exact BeforeI|].
        rewrite raw_value_set_value with (n:=n) by (assumption || lia).
        rewrite (proj2 (eqb_false i j)) by (intro Same; subst j; lia); exact At.
      * assert (Same:j=i) by (apply U_injective; lia); subst j; right; left; exists i; split; [exact I|].
        rewrite (raw_value_set_value a ob n m i i _ Current I I),eqb_refl; f_equal; congruence.
    + assert (Different:i<>j).
      { intro Same; subst j; rewrite Source in Marked.
        pose proof (proj2 (node_word_live bt c x Bound X)) as Live.
        pose proof (node_word_marked bt c y Bound Y) as High; rewrite <-Marked in High; lia. }
      right; left; exists j; split; [exact J|].
      rewrite (raw_value_set_value a ob n m i j _ Current I J),(proj2 (eqb_false i j) Different); exact Marked.
    + right; right; apply found_top_lower with cursor; [lia|].
      eapply found_top_live_frame; [exact Bound|exact Y| |exact Found].
      intros j J High Live; rewrite (raw_value_set_value a ob n m i j _ Current I J).
      rewrite (proj2 (eqb_false i j)) by (intro Same; subst j; lia); reflexivity.
  - lia.
Qed.
Print Assumptions top_mark.
End AguaLArenaSweepMark.
