(** The actual independent sweep slot transition selects only the proved
    free/keep/move/mark cases, using its real concrete hash and upward probe. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowHash
  AguaLArenaGrowSweepModel AguaLArenaGrowPlaceModel AguaLArenaGrowthValues AguaLArenaGrowthNodeValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertHashPath AguaLArenaReinsertPlaceModel
  AguaLArenaSweepInvariant AguaLArenaGrowUpPath AguaLArenaSweepFree AguaLArenaSweepKeep AguaLArenaSweepMark AguaLArenaSweepMove.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowHash AguaLArenaGrowSweepModel
  AguaLArenaGrowPlaceModel AguaLArenaGrowthValues AguaLArenaGrowthNodeValues AguaLArenaGrowthGeometry
  AguaLArenaReinsertHashPath AguaLArenaReinsertPlaceModel AguaLArenaSweepInvariant AguaLArenaGrowUpPath
  AguaLArenaSweepFree AguaLArenaSweepKeep AguaLArenaSweepMark AguaLArenaSweepMove.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepStepInvariant.
Definition OldSlots a ob oldn bt c KP m := forall i,U i<U oldn ->
  U (upRead m a ob i)<=U bt \/
  (LiveU bt (upRead m a ob i) /\ U (upRead m a ob i)<=U bt+U c /\
    KP (sub (sub (upRead m a ob i) bt) (W 1)) (sweepKey a ob i m)).
Local Opaque U W add mul sub.
Theorem sweep_slot_invariant kind a ob n oldn bt c KP hs m0 m cursor i ranges : RawLayout a ob n m0 ->
  U bt+U c+1<halfModulus -> U oldn<=U n -> 0<U n -> OldSlots a ob oldn bt c KP m0 -> GrowthHashOK kind c KP hs ->
  U i+1=U cursor -> TopInv a ob n oldn bt c KP hs m0 m cursor ranges ->
  TopInv a ob n oldn bt c KP hs m0 (fst (sweepSlot kind a n oldn ob bt i ranges m)) i
    (snd (sweepSlot kind a n oldn ob bt i ranges m)).
Proof.
  intros Layout Bound Upper Positive Old Hash Step Inv; unfold sweepSlot.
  destruct (U bt<?U (upRead m a ob i)) eqn:Live.
  - apply Z.ltb_lt in Live.
    pose proof (top_cursor_bound a ob n oldn bt c KP hs m0 m cursor ranges Inv) as Cursor.
    assert (OldI:U i<U oldn) by lia; assert (I:U i<U n) by lia.
    destruct (top_below a ob n oldn bt c KP hs m0 m cursor ranges Inv i ltac:(lia)) as [Value KeyRead].
    specialize (Old i OldI); rewrite <-Value,<-KeyRead in Old.
    destruct Old as [Free|[Unmarked [Count Key]]]; [lia|].
    destruct (live_node_index bt c (upRead m a ob i) Bound Live Count) as [X Node].
    set (x:=sub (sub (upRead m a ob i) bt) (W 1)) in *.
    assert (Source:upRead m a ob i=nodeWord bt x) by (symmetry; exact Node).
    pose proof (Hash x (sweepKey a ob i m) X Key) as Hashing.
    unfold sweepTest,sweepTarget,sweepHome; rewrite Hashing.
    set (h:=home (hs x) n); assert (H:U h<U n) by (apply home_bounded; exact Positive).
    destruct (U i<?U h) eqn:Above.
    + apply Z.ltb_lt in Above; set (j:=upProbe m a ob n bt h).
      destruct (up_probe_bound m a ob n bt h H) as [Low High]; fold j in Low,High.
      unfold placement; destruct (U (upRead m a ob j)<=?U bt) eqn:Free.
      * apply Z.leb_le in Free.
        destruct (up_probe_path m a ob n bt h H) as [distance [Span [At [Path Stopped]]]]; fold j in At.
        assert (Higher:U i<U j) by lia.
        assert (Home:U cursor<=U (home (hs x) n)) by (change (U cursor<=U h); lia).
        pose proof (top_move a ob n oldn bt c KP hs m0 m cursor i ranges x j distance
          Layout Bound Upper Step Inv X Source Key Higher High Free Home Span At Path) as Move.
        unfold reinsertPlacement in Move.
        rewrite (proj2 (eqb_false j i)) in Move by (intro Same; apply (f_equal U) in Same; lia).
        rewrite (proj2 (Z.leb_gt _ _)) in Move by (pose proof (U_range c); lia).
        rewrite Source; exact Move.
      * assert (Different:j<>i) by (intro Same; apply (f_equal U) in Same; lia).
        rewrite (proj2 (eqb_false j i) Different); cbn [fst snd]; rewrite Source.
        apply top_mark with cursor; assumption.
    + apply Z.ltb_ge in Above; unfold placement.
      rewrite (proj2 (Z.leb_gt _ _) Live); destruct (eqb h i) eqn:Home; cbn [fst snd].
      * apply eqb_spec in Home; apply top_keep with cursor x; assumption.
      * rewrite Source; apply top_mark with cursor; assumption.
  - apply Z.ltb_ge in Live; cbn [fst snd]; apply top_free with cursor; assumption.
Qed.
Print Assumptions sweep_slot_invariant.
End AguaLArenaSweepStepInvariant.
