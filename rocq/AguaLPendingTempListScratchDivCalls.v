(** Connect each mutating primitive to both actual arguments
    through the checked callers and the nested division loops. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListScratchLoops AguaLPendingTempListScratchDivArgs
  AguaLPendingTempListAfterDivFlow AguaLPendingPoolDiv AguaLPendingPoolDivStep
  AguaLPendingTempListAfterTier AguaCheckerSourcePart013 AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListScratchLoops AguaLPendingTempListScratchDivArgs.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchDivCalls.
Local Notation P := AguaCheckerSourceProgram.
Local Notation worker := AguaLPendingTempListAfterDivFlow.worker.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64 abiFuelM.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.

Lemma range_bound s : Window 0 1 s ->
  Below s <= U (poolIndex (locals s 0)) /\ U (poolIndex (locals s 0)) < 1099511627776 /\
  U (locals s 1) <= 9223372036854775808.
Proof.
  intros [Start Count]. split;[exact Start|]. split;[exact (proj2 (pool_index_bound _))|lia].
Qed.
Local Ltac limb Bound :=
  let Good := fresh "Good" in let Next := fresh "Next" in let ReadyAt := fresh "ReadyAt" in
  assign_step; assign_step;
  apply (single 9%nat 1%nat 4%nat);[reflexivity|reflexivity| |exact Bound];
  intros n v Good;
  apply (skip_prefix 9%nat 1%nat 4%nat);[reflexivity|reflexivity|intros w Next|exact Good];
  apply (skip_prefix 9%nat 1%nat 4%nat);[reflexivity|reflexivity|intros y ReadyAt|exact Next];
  apply (stored 9%nat 1%nat 4%nat);[reflexivity|exact ReadyAt].
Lemma entry name fd k s :
  worker name = true -> lookup P name = Some fd -> Window 0 1 s ->
  Scope k (body fd) s.
Proof.
  intros Pick Find Start. pose proof (range_bound _ Start) as Bound.
  unfold AguaLPendingTempListAfterDivFlow.worker in Pick.
  apply existsb_exists in Pick as [f [Names Eq]]. apply String.eqb_eq in Eq. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - rewrite AguaLPendingPoolDivStep.add_code in Find. injection Find as Decl. subst fd.
    cbn [body AguaLPendingPoolDivStep.limbBody AguaLPendingPoolDivStep.sweep AguaCheckerSourceFn0425].
    limb Bound.
  - rewrite AguaLPendingPoolDivStep.shl_code in Find. injection Find as Decl. subst fd.
    cbn [body AguaLPendingPoolDivStep.shlBody AguaLPendingPoolDivStep.shlLoop AguaCheckerSourceFn0438].
    assign_step. assign_step. assign_step.
    apply (single 7%nat 1%nat 3%nat);[reflexivity|reflexivity| |exact Bound].
    intros n v Good. apply (skip_prefix 7%nat 1%nat 3%nat);[reflexivity|reflexivity|intros w Next|exact Good].
    apply (stored 7%nat 1%nat 3%nat);[reflexivity|exact Next].
  - rewrite AguaLPendingPoolDivStep.sub_code in Find. injection Find as Decl. subst fd.
    cbn [body AguaLPendingPoolDivStep.limbBody AguaLPendingPoolDivStep.sweep AguaCheckerSourceFn0440].
    limb Bound.
Qed.
Section Paths.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma route owner k c s : At owner k c s -> Route k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - apply AguaLPendingTempListScratchDivArgs.silent. pose proof (AguaLPendingTempListAfterDivFlow.closed _
      AguaLPendingTempListAfterDivFlow.checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Bad|Clear];[discriminate Bad|exact Clear].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct b;[exact (proj1 IH)|exact (proj2 IH)].
  - destruct IH as (Q & Start & Keep & Body). exact (Body (Datatypes.S k) s Start).
  - destruct IH as (Q & Start & Keep & Body).
    exists Q. exact (conj (Keep k s mid Start Prefix) (conj Keep Body)).
  - pose proof (AguaLPendingTempListAfterDivFlow.closed _
      AguaLPendingTempListAfterDivFlow.checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (AguaLPendingTempListScratchDivArgs.silent _ _ _ Clear)].
    unfold AguaLPendingTempListAfterDivFlow.special in Special.
    apply orb_true_iff in Special as [Div|Step].
    + apply String.eqb_eq in Div. subst name.
      pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) as Enter.
      rewrite AguaLPendingPoolDiv.code in Lookup. injection Lookup as Decl. subst fd.
      apply start_div. exact (AguaLPendingTempListAfterTier.capacity input pins _ _ _ _ Enter eq_refl).
    + apply String.eqb_eq in Step. subst name. rewrite AguaLPendingPoolDivStep.step_code in Lookup.
      injection Lookup as Decl. subst fd. apply start_step. exact (IH eq_refl values Args).
Qed.
Theorem reached owner k c s : At owner k c s -> worker owner = true -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - destruct (IH Pick) as (Q & Start & Keep & Body).
    exact (Body (Datatypes.S k) s Start Test).
  - destruct (IH Pick) as (Q & Start & Keep & Body).
    exists Q. exact (conj (Keep k s mid Start Test Prefix) (conj Keep Body)).
  - assert (Yes : AguaLPendingTempListAfterDivFlow.watch name = true).
    { unfold AguaLPendingTempListAfterDivFlow.watch. rewrite Pick. apply orb_true_r. }
    exact (entry _ _ _ _ Pick Lookup (route _ _ _ _ Parent Yes _ Args)).
Qed.
End Paths.
End AguaLPendingTempListScratchDivCalls.
