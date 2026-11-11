(** Induction over the complete actual finite top-down sweep: every slot
    transition uses the concrete hash/probe/store invariant proof. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowSweepModel
  AguaLArenaGrowthGeometry AguaLArenaReinsertHashPath AguaLArenaSweepInvariant AguaLArenaSweepStepInvariant.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowSweepModel AguaLArenaGrowthGeometry
  AguaLArenaReinsertHashPath AguaLArenaSweepInvariant AguaLArenaSweepStepInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepLoopInvariant.
Local Opaque U W add mul sub.
Theorem sweep_fuel_invariant fuel kind a ob n oldn bt c KP hs m0 m cursor ranges :
  RawLayout a ob n m0 -> U bt+U c+1<halfModulus -> U oldn<=U n -> 0<U n ->
  OldSlots a ob oldn bt c KP m0 -> GrowthHashOK kind c KP hs -> U cursor=Z.of_nat fuel ->
  TopInv a ob n oldn bt c KP hs m0 m cursor ranges ->
  TopInv a ob n oldn bt c KP hs m0 (fst (sweepFuel fuel kind a n oldn ob bt cursor ranges m)) (W 0)
    (snd (sweepFuel fuel kind a n oldn ob bt cursor ranges m)).
Proof.
  intros Layout Bound Upper Positive Old Hash; revert m cursor ranges.
  induction fuel as [|fuel IH]; intros m cursor ranges Budget Inv.
  - assert (Zero:cursor=W 0) by (apply U_injective; rewrite zero_unsigned; exact Budget).
    subst cursor; exact Inv.
  - assert (Next:U (sub cursor (W 1))=Z.of_nat fuel).
    { rewrite sub_unsigned,one_unsigned,Budget,Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat fuel)-1) with (Z.of_nat fuel) by lia.
      rewrite Z.mod_small; [reflexivity|pose proof (U_range cursor); rewrite Budget,Nat2Z.inj_succ in H; lia]. }
    cbn [sweepFuel]; apply IH; [exact Next|].
    apply sweep_slot_invariant with cursor; try assumption; rewrite Next,Budget,Nat2Z.inj_succ; lia.
Qed.
Theorem sweep_invariant kind a ob n oldn bt c KP hs m0 m cursor ranges :
  RawLayout a ob n m0 -> U bt+U c+1<halfModulus -> U oldn<=U n -> 0<U n ->
  OldSlots a ob oldn bt c KP m0 -> GrowthHashOK kind c KP hs ->
  TopInv a ob n oldn bt c KP hs m0 m cursor ranges ->
  TopInv a ob n oldn bt c KP hs m0 (fst (sweep kind a n oldn ob bt cursor ranges m)) (W 0)
    (snd (sweep kind a n oldn ob bt cursor ranges m)).
Proof.
  intros Layout Bound Upper Positive Old Hash Inv; unfold sweep; apply sweep_fuel_invariant; try assumption.
  rewrite Z2Nat.id by exact (proj1 (U_range cursor)); reflexivity.
Qed.
Print Assumptions sweep_invariant.
End AguaLArenaSweepLoopInvariant.
