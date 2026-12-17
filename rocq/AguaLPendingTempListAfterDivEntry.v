(** The first length guard makes the base of the remainder slice
    stay in the active tier. This proof reaches div_step without
    requiring later division iterations or either nat_trim to finish. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingPoolDiv AguaLPendingPoolDivStep AguaLPendingSliceGuards
  AguaLPendingSliceDirect AguaLPendingSliceSingle AguaLPendingSliceBounds
  AguaLPendingSliceCopies AguaLPendingTempListAfterTier AguaLPendingTempListAfterHigh
  AguaLPendingTempListAfterDivFlow AguaCheckerSourcePart013 AguaCheckerSourcePart033
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceBounds AguaLPendingTempListAfterDivFlow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterDivEntry.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U abiFuelM add sub exec invoke.
Local Ltac assign :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Lemma start k s :
  Capacity (heap s) -> poolTier (poolTop (heap s)) = W 1 ->
  Scope k (body AguaCheckerSourceFn1065) s.
Proof.
  intros Cap High. rewrite AguaLPendingPoolDiv.layout. unfold AguaLPendingPoolDiv.reserve.
  split;[exact I|]. intros t Read. rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read).
  assign. assign. split;[apply silent;reflexivity|]. intros u Branch.
  rewrite (AguaLPendingSliceSingle.stopped_branch _ _ _ _ _ _ _ _ Branch).
  assign. split;[apply silent;reflexivity|]. intros a Guard.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Guard) as [Eq Test]. subst a.
  change (Ok (U (AguaLPendingSliceGuards.free (heap s)) <? U (locals s 1)) = Ok false) in Test.
  injection Test as Room. apply Z.ltb_ge in Room.
  pose proof (AguaLPendingSliceGuards.fits (heap s) (locals s 1) Cap Room) as Fits.
  pose proof (pool_room_small _ _ _ (proj1 Cap) Fits) as Limit.
  split;[apply silent;reflexivity|]. intros b Check.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Check) as [Same _]. subst b.
  assign. apply (active _ 6%nat). split;[reflexivity|]. split;[reflexivity|].
  change (poolTier (add (poolTop (heap s)) (locals s 1)) = W 1).
  rewrite (pool_slice_tier _ _ Limit). exact High.
Qed.
Lemma limb k s : poolTier (locals s 0) = W 1 -> Scope k (body AguaCheckerSourceFn0439) s.
Proof.
  intro High. apply (active _ 0%nat). exact (conj eq_refl (conj eq_refl High)).
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma path owner k c s : At owner k c s -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - apply silent. destruct (proj1 (orb_true_iff _ _) (closed _ checked _ _ Lookup)) as [Bad|Clear].
    + discriminate Bad.
    + exact Clear.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct b;[exact (proj1 IH)|exact (proj2 IH)].
  - destruct IH as [Clear|[j HeldAt]].
    + exact (silent _ _ _ Clear).
    + exact (active _ _ _ _ HeldAt).
  - destruct IH as [Clear|[j HeldAt]].
    + left. exact Clear.
    + right. exists j.
      exact (conj (proj1 HeldAt) (conj (proj1 (proj2 HeldAt)) (keep _ _ _ _ _ HeldAt Prefix))).
  - pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (silent _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Div|Step].
    + apply String.eqb_eq in Div. subst name.
      pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) as Enter.
      rewrite AguaLPendingPoolDiv.code in Lookup. injection Lookup as Eq. subst fd.
      apply start.
      * exact (AguaLPendingTempListAfterTier.capacity input pins _ _ _ _ Enter eq_refl).
      * exact (AguaLPendingTempListAfterHigh.high input pins _ _ _ _ Enter eq_refl).
    + apply String.eqb_eq in Step. subst name. rewrite AguaLPendingPoolDivStep.step_code in Lookup.
      injection Lookup as Eq. subst fd. apply limb. exact (IH eq_refl values Args).
Qed.
Theorem input_tier owner k outputs f args s vs :
  At owner (Datatypes.S k) (Call outputs f args) s ->
  worker f = true -> evalArgs args s = Ok vs -> poolTier (localsInit vs 0) = W 1.
Proof.
  intros Path Worker Args.
  assert (Watched : watch f = true) by (unfold watch;rewrite Worker;apply orb_true_r).
  exact (path _ _ _ _ Path Watched vs Args).
Qed.
End Actual.
End AguaLPendingTempListAfterDivEntry.
Print Assumptions AguaLPendingTempListAfterDivEntry.start
  AguaLPendingTempListAfterDivEntry.path AguaLPendingTempListAfterDivEntry.input_tier.
