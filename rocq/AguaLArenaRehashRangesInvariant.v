(** Both actual marked ranges preserve every node and finish with the full
    slot/lookup relation. The second budget reset is already in rangesModel. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowthGeometry
  AguaLArenaGrowthFinished AguaLArenaReinsertInvariant AguaLArenaReinsertHashPath
  AguaLArenaRehashModel AguaLArenaRehashRanges AguaLArenaRehashInvariant.
Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowthGeometry AguaLArenaGrowthFinished
  AguaLArenaReinsertInvariant AguaLArenaReinsertHashPath AguaLArenaRehashModel AguaLArenaRehashRanges AguaLArenaRehashInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashRangesInvariant.
Definition InSecond ranges j := U (rangeB0 ranges)<=U j /\ U j<U (rangeB1 ranges).
Theorem ranges_reinsertion_invariant kind a n2 budget ob bt c KP hs ranges m0 m mf :
  RawLayout a ob n2 m0 -> U (rangeA1 ranges)<=U n2 -> U (rangeB1 ranges)<=U n2 -> 0<U n2 ->
  U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  ReinsInv a ob n2 (rangeA1 ranges) bt c KP hs (InSecond ranges) m0 m (rangeA0 ranges) ->
  rangesModel kind a n2 budget ob bt ranges m=Some mf ->
  ReinsInv a ob n2 (rangeB1 ranges) bt c KP hs (fun _=>False) m0 mf (rangeB1 ranges) /\
  RawSlotsOK a ob n2 bt c KP hs mf.
Proof.
  intros Layout A B Positive Bound Hash Inv Run; unfold rangesModel in Run.
  destruct (rehash kind a n2 ob bt (rangeA0 ranges) (rangeA1 ranges) budget m) as [[mid remaining]|] eqn:First; [|discriminate].
  destruct (rehash kind a n2 ob bt (rangeB0 ranges) (rangeB1 ranges) budget mid) as [[last finalBudget]|] eqn:Second; [|discriminate].
  inversion Run; subst last.
  pose proof (rehash_invariant kind a ob n2 (rangeA1 ranges) bt c KP hs (InSecond ranges) m0
    (rangeA0 ranges) budget m mid remaining Layout A Positive Bound Hash Inv First) as AfterFirst.
  assert (BeforeSecond:ReinsInv a ob n2 (rangeB1 ranges) bt c KP hs (fun _=>False) m0 mid (rangeB0 ranges)).
  { eapply reins_weaken; [exact AfterFirst|].
    intros j [[Lo Hi]|Later]; [lia|left; exact Later]. }
  pose proof (rehash_invariant kind a ob n2 (rangeB1 ranges) bt c KP hs (fun _=>False) m0
    (rangeB0 ranges) budget mid mf finalBudget Layout B Positive Bound Hash BeforeSecond Second) as Final.
  split; [exact Final|]; eapply reins_finished; [exact Bound|reflexivity|exact Final].
Qed.
Print Assumptions ranges_reinsertion_invariant.
End AguaLArenaRehashRangesInvariant.
