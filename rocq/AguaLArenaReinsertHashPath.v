(** The actual four-way growth hash and wrapped probe supply the exact
    logical home/path needed for invariant preservation of a marked entry. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowHash
  AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaGrowthNodeValues AguaLArenaReinsertInvariant
  AguaLArenaReinsertInnerModel AguaLArenaReinsertProbePath AguaLArenaReinsertPlacementInvariant.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowHash AguaLArenaGrowSweepModel
  AguaLArenaGrowthValues AguaLArenaGrowthNodeValues AguaLArenaReinsertInvariant AguaLArenaReinsertInnerModel
  AguaLArenaReinsertProbePath AguaLArenaReinsertPlacementInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertHashPath.
Definition GrowthHashOK kind c (KP:word->word->Prop) (hs:word->word) :=
  forall x q,U x<U c -> KP x q -> growthHash kind q=hs x.
Theorem inner_probe_logical_path kind a ob n upper bt c KP hs later m0 m i j : 0<U n -> U i<U n ->
  U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  ReinsInv a ob n upper bt c KP hs later m0 m i -> halfModulus<=U (upRead m a ob i) ->
  innerProbe kind a n ob bt i m=Some j ->
  U j<U n /\ exists distance,
    j=walk n (home (hs (markedIndex bt (upRead m a ob i))) n) distance /\
    (forall e,(e<distance)%nat -> walk n (home (hs (markedIndex bt (upRead m a ob i))) n) e<>i /\
      LiveU bt (upRead m a ob (walk n (home (hs (markedIndex bt (upRead m a ob i))) n) e))) /\
    (j=i \/ ~LiveU bt (upRead m a ob j)).
Proof.
  intros Positive I Bound Hash Inv Marked Probe.
  assert (Base:U bt<halfModulus) by (pose proof (U_range c); lia).
  destruct (reins_marked_slot a ob upper bt c KP later m i i Base
    (reins_slots a ob n upper bt c KP hs later m0 m i Inv i I) Marked) as [Live [Count [Key Range]]].
  destruct (live_node_index bt c (sub (upRead m a ob i) markWord) Bound Live Count) as [Index Value].
  pose proof (Hash (markedIndex bt (upRead m a ob i)) (sweepKey a ob i m) Index Key) as Matching.
  unfold innerProbe,sweepHome in Probe; rewrite Matching in Probe.
  exact (reinsert_probe_path m a ob n i bt (home (hs (markedIndex bt (upRead m a ob i))) n) (W 0) j
    (home_bounded _ n Positive) Probe).
Qed.
Print Assumptions inner_probe_logical_path.
End AguaLArenaReinsertHashPath.
