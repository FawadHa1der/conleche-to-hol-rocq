(** Full outer marked-range scan preserves the complete slot/node
    invariant and finishes at the range end, retaining real abort behavior. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowthGeometry
  AguaLArenaReinsertInvariant AguaLArenaReinsertHashPath AguaLArenaReinsertChainInvariant
  AguaLArenaReinsertAdvance AguaLArenaRehashModel.
Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant
  AguaLArenaReinsertHashPath AguaLArenaReinsertChainInvariant AguaLArenaReinsertAdvance AguaLArenaRehashModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashInvariant.
Theorem rehash_fuel_invariant fuel kind a ob n upper bt c KP hs later m0 i e m mf ef :
  RawLayout a ob n m0 -> U upper<=U n -> 0<U n -> U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  (Z.to_nat (U upper-U i)<=fuel)%nat -> ReinsInv a ob n upper bt c KP hs later m0 m i ->
  rehashFuel fuel kind a n ob bt i upper e m=Some (mf,ef) -> ReinsInv a ob n upper bt c KP hs later m0 mf upper.
Proof.
  intros Layout Upper Positive Bound Hash; revert i e m mf ef.
  induction fuel as [|fuel IH]; intros i e m mf ef Enough Inv Run; cbn [rehashFuel] in Run.
  - inversion Run; subst mf ef; apply reins_range_done with i; [lia|exact Inv].
  - destruct (U i<?U upper) eqn:More.
    + apply Z.ltb_lt in More.
      destruct (rehashSlot kind a n ob bt i e m) as [[mid budget]|] eqn:Slot; [|discriminate].
      destruct (inner_chain_invariant kind a ob n upper bt c KP hs later m0 i e m mid budget
        Layout Upper More Positive Bound Hash Inv Slot) as [NextInv Done].
      eapply IH; [|exact (reins_advance a ob n upper bt c KP hs later m0 mid i More NextInv Done)|exact Run].
      rewrite (probe_budget_next upper i More) in Enough; lia.
    + apply Z.ltb_ge in More; inversion Run; subst mf ef; apply reins_range_done with i; assumption.
Qed.
Theorem rehash_invariant kind a ob n upper bt c KP hs later m0 i e m mf ef :
  RawLayout a ob n m0 -> U upper<=U n -> 0<U n -> U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  ReinsInv a ob n upper bt c KP hs later m0 m i ->
  rehash kind a n ob bt i upper e m=Some (mf,ef) -> ReinsInv a ob n upper bt c KP hs later m0 mf upper.
Proof.
  intros Layout Upper Positive Bound Hash Inv Run; unfold rehash in Run;
    eapply rehash_fuel_invariant; try eassumption; reflexivity.
Qed.
Print Assumptions rehash_invariant.
End AguaLArenaRehashInvariant.
