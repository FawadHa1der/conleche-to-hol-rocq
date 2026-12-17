(** All five generated pointwise loops. Their guard checks
    local 5, including the carry offset on addition. The two
    nat_limb calls do not move CTL[0] or the address registers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchPointwise.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac header :=
  split;[exact I|];intros u Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign_step;assign_step.
Local Ltac two_calls base :=
  let Good := fresh "Good" in let Next := fresh "Next" in let Last := fresh "Last" in
  intros n v Good; apply (skip_prefix base 5%nat 6%nat);[reflexivity|reflexivity|intros w Next|exact Good];
  apply (skip_prefix base 5%nat 6%nat);[reflexivity|reflexivity|intros r Last|exact Next];
  apply (stored base 5%nat 6%nat);[reflexivity|exact Last].
Lemma addition k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1054) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1054]. header. assign_step.
  apply (pass_header _ 10%nat 11%nat);[reflexivity|reflexivity|intros t After|].
  - apply (ordinary_guard _ 10%nat 11%nat 5%nat);[right;reflexivity|intro Checked|exact After].
    apply (carry 11%nat 5%nat 6%nat);[reflexivity|reflexivity| |exact Checked]. two_calls (11%nat).
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
Lemma subtraction k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1118) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1118]. header. assign_step.
  apply (pass_header _ 10%nat 11%nat);[reflexivity|reflexivity|intros t After|].
  - apply (ordinary_guard _ 10%nat 11%nat 5%nat);[left;reflexivity|intro Checked|exact After].
    apply (single 11%nat 5%nat 6%nat);[reflexivity|reflexivity| |exact Checked]. two_calls (11%nat).
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
Lemma conjunction k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1080) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1080]. header. assign_step.
  apply (pass_header _ 9%nat 10%nat);[reflexivity|reflexivity|intros t After|].
  - apply (ordinary_guard _ 9%nat 10%nat 5%nat);[left;reflexivity|intro Checked|exact After].
    apply (single 10%nat 5%nat 6%nat);[reflexivity|reflexivity| |exact Checked]. two_calls (10%nat).
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
Lemma disjunction k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1085) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1085]. header. assign_step.
  apply (pass_header _ 9%nat 10%nat);[reflexivity|reflexivity|intros t After|].
  - apply (ordinary_guard _ 9%nat 10%nat 5%nat);[left;reflexivity|intro Checked|exact After].
    apply (single 10%nat 5%nat 6%nat);[reflexivity|reflexivity| |exact Checked]. two_calls (10%nat).
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
Lemma exclusive k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1124) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1124]. header. assign_step.
  apply (pass_header _ 9%nat 10%nat);[reflexivity|reflexivity|intros t After|].
  - apply (ordinary_guard _ 9%nat 10%nat 5%nat);[left;reflexivity|intro Checked|exact After].
    apply (single 10%nat 5%nat 6%nat);[reflexivity|reflexivity| |exact Checked]. two_calls (10%nat).
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
End AguaLPendingTempListScratchPointwise.
