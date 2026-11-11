(** Physical frame of every successful finite marked-entry displacement
    and both outer range scans; failed budgets are propagated explicitly. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaReinsertProbeModel
  AguaLArenaReinsertPlaceModel AguaLArenaReinsertInnerModel AguaLArenaRehashModel AguaLArenaRehashRanges.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaReinsertProbeModel AguaLArenaReinsertPlaceModel
  AguaLArenaReinsertInnerModel AguaLArenaRehashModel AguaLArenaRehashRanges.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertMemoryFrame.
Local Opaque U W add mul sub.
Theorem reinsert_place_frame a ob i j v q m : GrowthFrame a m (fst (reinsertPlacement a ob i j v q m)).
Proof.
  unfold reinsertPlacement; destruct (eqb j i); cbn [fst];
    [apply growth_frame_store|destruct (halfModulus<=?U (AguaLArenaGrowUpModel.AguaLArenaGrowUpModel.upRead m a ob j));
      cbn [fst]; repeat apply growth_frame_write; apply growth_frame_refl].
Qed.
Theorem inner_place_frame a ob i j v m : GrowthFrame a m (fst (innerPlace a ob i j v m)).
Proof. unfold innerPlace; apply reinsert_place_frame. Qed.
Theorem inner_fuel_frame fuel kind a n ob bt i e v m mf ef :
  innerFuel fuel kind a n ob bt i e v m=Some (mf,ef) -> GrowthFrame a m mf.
Proof.
  revert e v m mf ef; induction fuel as [|fuel IH]; intros e v m mf ef Run; cbn [innerFuel] in Run.
  - destruct (halfModulus<=?U v); [discriminate|]; inversion Run; apply growth_frame_refl.
  - destruct (halfModulus<=?U v); [|inversion Run; apply growth_frame_refl].
    destruct (eqb e (W 0)); [discriminate|].
    destruct (innerProbe kind a n ob bt i m) as [j|] eqn:Probe; [|discriminate].
    eapply growth_frame_trans; [apply inner_place_frame|eapply IH; exact Run].
Qed.
Theorem inner_chain_frame kind a n ob bt i e v m mf ef :
  innerChain kind a n ob bt i e v m=Some (mf,ef) -> GrowthFrame a m mf.
Proof. unfold innerChain; apply inner_fuel_frame. Qed.
Theorem rehash_fuel_frame fuel kind a n ob bt i upper e m mf ef :
  rehashFuel fuel kind a n ob bt i upper e m=Some (mf,ef) -> GrowthFrame a m mf.
Proof.
  revert i e m mf ef; induction fuel as [|fuel IH]; intros i e m mf ef Run; cbn [rehashFuel] in Run.
  - inversion Run; apply growth_frame_refl.
  - destruct (U i<?U upper); [|inversion Run; apply growth_frame_refl].
    destruct (rehashSlot kind a n ob bt i e m) as [[mid budget]|] eqn:Slot; [|discriminate].
    eapply growth_frame_trans; [eapply inner_chain_frame; exact Slot|eapply IH; exact Run].
Qed.
Theorem rehash_frame kind a n ob bt i upper e m mf ef :
  rehash kind a n ob bt i upper e m=Some (mf,ef) -> GrowthFrame a m mf.
Proof. unfold rehash; apply rehash_fuel_frame. Qed.
Theorem ranges_frame kind a n2 n ob bt ranges m mf :
  rangesModel kind a n2 n ob bt ranges m=Some mf -> GrowthFrame a m mf.
Proof.
  unfold rangesModel; destruct (rehash kind a n2 ob bt (AguaLArenaGrowMarks.AguaLArenaGrowMarks.rangeA0 ranges)
    (AguaLArenaGrowMarks.AguaLArenaGrowMarks.rangeA1 ranges) n m) as [[mid budget]|] eqn:First; [|discriminate].
  destruct (rehash kind a n2 ob bt (AguaLArenaGrowMarks.AguaLArenaGrowMarks.rangeB0 ranges)
    (AguaLArenaGrowMarks.AguaLArenaGrowMarks.rangeB1 ranges) n mid) as [[last finalBudget]|] eqn:Second; [|discriminate].
  intro Run; inversion Run; subst last; eapply growth_frame_trans; eapply rehash_frame; eassumption.
Qed.
Print Assumptions ranges_frame.
End AguaLArenaReinsertMemoryFrame.
