(** The move-to-free-slot branch preserves the full sweep invariant,
    retaining old nodes and giving the moved source its new lookup path. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowthValues AguaLArenaReinsertInvariant
  AguaLArenaReinsertPlaceModel AguaLArenaReinsertMemoryFrame AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations
  AguaLArenaSweepInvariant AguaLArenaSweepPaths AguaLArenaSweepKeep AguaLArenaSweepMovePaths.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthFrame
  AguaLArenaGrowthGeometry AguaLArenaGrowthValues AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel
  AguaLArenaReinsertMemoryFrame AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations
  AguaLArenaSweepInvariant AguaLArenaSweepPaths AguaLArenaSweepKeep AguaLArenaSweepMovePaths.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepMove.
Local Opaque U W add mul sub.
Theorem top_move a ob n oldn bt c KP hs m0 m cursor i ranges x j distance : RawLayout a ob n m0 ->
  U bt+U c+1<halfModulus -> U oldn<=U n -> U i+1=U cursor ->
  TopInv a ob n oldn bt c KP hs m0 m cursor ranges -> U x<U c ->
  upRead m a ob i=nodeWord bt x -> KP x (sweepKey a ob i m) -> U i<U j -> U j<U n ->
  U (upRead m a ob j)<=U bt -> U cursor<=U (home (hs x) n) ->
  U (home (hs x) n)+Z.of_nat distance<U n -> j=walk n (home (hs x) n) distance ->
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e))) ->
  TopInv a ob n oldn bt c KP hs m0
    (fst (reinsertPlacement a ob i j (nodeWord bt x) (sweepKey a ob i m) m)) i ranges.
Proof.
  intros Layout Bound Upper Step [Frame H0 H1 Below Above Nodes Cursor AEnd ABound BEnd BBound]
    X Source Key Higher J Free Home Span At Path.
  pose proof (raw_layout_frame a ob n m0 m Frame Layout) as Current.
  assert (I:U i<U n) by lia; assert (Before:U i<U cursor) by lia.
  assert (Different:j<>i) by (intro Same; apply (f_equal U) in Same; lia).
  assert (Unmarked:U (upRead m a ob j)<halfModulus) by (pose proof (U_range c); lia).
  set (moved:=fst (reinsertPlacement a ob i j (nodeWord bt x) (sweepKey a ob i m) m)).
  assert (Values:forall k,U k<U n -> upRead moved a ob k=
    if eqb i k then W 0 else if eqb j k then nodeWord bt x else upRead m a ob k).
  { intros k K; unfold moved; rewrite (reinsert_values a ob n i j k _ _ m Current I J K),
      (proj2 (eqb_false j i) Different),(proj2 (Z.leb_gt _ _) Unmarked); reflexivity. }
  assert (Keys:forall k,U k<U n -> sweepKey a ob k moved=
    if eqb j k then sweepKey a ob i m else sweepKey a ob k m).
  { intros k K; unfold moved; rewrite (reinsert_keys a ob n i j k _ _ m Current I J K),
      (proj2 (eqb_false j i) Different),(proj2 (Z.leb_gt _ _) Unmarked); reflexivity. }
  pose proof (move_new_found a ob n bt hs cursor i j (sweepKey a ob i m) m x distance
    Current I J Before Free Home Span At Path) as NewFound; fold moved in NewFound.
  change (TopInv a ob n oldn bt c KP hs m0 moved i ranges); constructor; try assumption.
  - eapply growth_frame_trans; [exact Frame|apply reinsert_place_frame].
  - unfold moved; rewrite reinsert_headers with (n:=n) by (assumption || (rewrite zero_unsigned; lia)); exact H0.
  - unfold moved; rewrite reinsert_headers with (n:=n) by (assumption || (rewrite one_unsigned; lia)); exact H1.
  - intros k K; rewrite Values,Keys by lia.
    rewrite (proj2 (eqb_false i k)) by (intro Same; subst k; lia).
    rewrite (proj2 (eqb_false j k)) by (intro Same; subst k; lia); apply Below; lia.
  - intros k Lower K; unfold RawSlotOK; rewrite Values,Keys by exact K.
    destruct (eqb i k) eqn:Here; [left; rewrite zero_unsigned; exact (proj1 (U_range bt))|].
    destruct (eqb j k) eqn:There.
    + right; left; split; [apply node_word_live with c; assumption|]; split.
      * rewrite (node_word_value bt c x Bound X); lia.
      * rewrite (node_index_exact bt c x Bound X); exact Key.
    + apply eqb_false in Here; apply Above; [assert (U i<>U k) by (intro Same; apply U_injective in Same; contradiction); lia|exact K].
  - intros y Y; destruct (Nodes y Y) as [[k [Lower Old]]|[[k [K Marked]]|Found]].
    + destruct (Z.lt_ge_cases (U k) (U i)) as [BeforeI|AtI].
      * left; exists k; split; [exact BeforeI|]; rewrite Values by lia.
        rewrite (proj2 (eqb_false i k)),(proj2 (eqb_false j k)) by (intro Same; subst k; lia); exact Old.
      * assert (Same:k=i) by (apply U_injective; lia); subst k.
        assert (YX:y=x) by (apply node_word_injective with bt c; try assumption; rewrite <-Old; exact Source).
        subst y; right; right; exact NewFound.
    + assert (NotI:i<>k).
      { intro Same; subst k; rewrite Source in Marked; pose proof (proj2 (node_word_live bt c x Bound X)) as Low;
          pose proof (node_word_marked bt c y Bound Y) as High; rewrite <-Marked in High; lia. }
      assert (NotJ:j<>k).
      { intro Same; subst k; rewrite Marked in Unmarked; pose proof (node_word_marked bt c y Bound Y); lia. }
      right; left; exists k; split; [exact K|]; rewrite Values by exact K;
        rewrite (proj2 (eqb_false i k) NotI),(proj2 (eqb_false j k) NotJ); exact Marked.
    + right; right; apply found_top_lower with cursor; [lia|].
      eapply found_top_live_frame; [exact Bound|exact Y| |exact Found].
      intros k K High Live; apply move_live_above with n bt cursor; assumption.
  - lia.
  - destruct AEnd; [left; assumption|right; lia].
  - destruct BEnd; [left; assumption|right; lia].
Qed.
Print Assumptions top_move.
End AguaLArenaSweepMove.
