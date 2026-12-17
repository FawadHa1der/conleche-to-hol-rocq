(** Actual call arity supplies the initialized local counters.
    The capacity and high-tier facts both come from the loaded
    prefix. The store proof requires no knowledge of the operand
    representation or feasibility of a later successful return. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLInlineBody AguaLPendingSliceBinary AguaLPendingPoolSites AguaLPendingSliceScratch
  AguaLPendingTempListAfterDivFlow AguaLPendingTempListAfterWrites
  AguaLPendingTempListAfterTier AguaLPendingTempListAfterHigh
  AguaLPendingTempListScratchClock AguaLPendingTempListScratchPointwise AguaLPendingTempListScratchShift
  AguaLPendingTempListScratchMultiply AguaLPendingTempListScratchDivide AguaLPendingTempListScratchDivCalls
  AguaCheckerSourcePart032 AguaCheckerSourcePart033 AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchArithmetic.
Local Notation P := AguaCheckerSourceProgram.
Local Notation binary := AguaLPendingPoolSites.binary.
Local Notation worker := AguaLPendingTempListAfterDivFlow.worker.
Definition arithmetic f := binary f || worker f.
Lemma domains f : binary f = true ->
  AguaLPendingTempListAfterTier.direct f = true /\ AguaLPendingSliceScratch.outside f = false.
Proof.
  unfold AguaLPendingPoolSites.binary. intro Pick. apply existsb_exists in Pick as [name [Names Same]].
  apply String.eqb_eq in Same. subst f.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;split;reflexivity.
Qed.
Local Ltac identify fn parameter H :=
  change (Some fn = Some parameter) in H; injection H as Eq; subst parameter.
Lemma start_binary name fd k s :
  binary name = true -> lookup P name = Some fd ->
  Capacity (heap s) -> poolTier (poolTop (heap s)) = W 1 ->
  AguaLPendingTempListScratchClock.Budget k -> locals s 6 = W 0 -> locals s 7 = W 0 ->
  Scope k (body fd) s.
Proof.
  intros Pick Find Cap High Budget A B. unfold AguaLPendingPoolSites.binary in Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - identify AguaCheckerSourceFn1054 fd Find. exact (AguaLPendingTempListScratchPointwise.addition _ _ Cap).
  - identify AguaCheckerSourceFn1118 fd Find. exact (AguaLPendingTempListScratchPointwise.subtraction _ _ Cap).
  - identify AguaCheckerSourceFn1065 fd Find. exact (AguaLPendingTempListScratchDivide.entry _ _ Cap B).
  - identify AguaCheckerSourceFn1080 fd Find. exact (AguaLPendingTempListScratchPointwise.conjunction _ _ Cap).
  - identify AguaCheckerSourceFn1085 fd Find. exact (AguaLPendingTempListScratchPointwise.disjunction _ _ Cap).
  - identify AguaCheckerSourceFn1089 fd Find. exact (AguaLPendingTempListScratchMultiply.entry _ _ Budget A B High).
  - identify AguaCheckerSourceFn1114 fd Find. exact (AguaLPendingTempListScratchShift.shl _ _ Cap).
  - identify AguaCheckerSourceFn1116 fd Find. exact (AguaLPendingTempListScratchShift.shr _ _ Cap).
  - identify AguaCheckerSourceFn1124 fd Find. exact (AguaLPendingTempListScratchPointwise.exclusive _ _ Cap).
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64 abiFuelM.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma reached owner k c s : At owner k c s -> binary owner = true -> Scope k c s.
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
  - pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) as Enter.
    pose proof (proj1 (AguaLPendingSliceBinary.reached _ _ _ _ _ _ Parent)) as Size.
    cbn [AguaLPendingSliceBinary.sized] in Size. rewrite Pick in Size. cbn [negb orb] in Size.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Size.
    destruct (domains _ Pick) as [Direct Hot].
    apply (start_binary name fd k _ Pick Lookup).
    + exact (AguaLPendingTempListAfterTier.capacity input pins _ _ _ _ Enter Direct).
    + exact (AguaLPendingTempListAfterHigh.high input pins _ _ _ _ Enter Hot).
    + exact (AguaLPendingTempListScratchClock.budget _ _ _ _ _ Enter).
    + destruct values as [|a [|b [|c [|d [|e es]]]]];try discriminate Size;reflexivity.
    + destruct values as [|a [|b [|c [|d [|e es]]]]];try discriminate Size;reflexivity.
Qed.
Theorem position owner k a tier j e s x :
  At owner k (St64T a tier j e) s -> arithmetic owner = true ->
  AguaLPendingTempListAfterWrites.constant e = false -> evalE j s = Ok x ->
  U (poolIndex (poolTop (heap s))) <= U x.
Proof.
  intros Path Pick Nonconstant Index. unfold arithmetic in Pick.
  apply orb_true_iff in Pick as [Main|Limb].
  - exact (reached _ _ _ _ Path Main Nonconstant _ Index).
  - exact (AguaLPendingTempListScratchDivCalls.reached input pins _ _ _ _ Path Limb Nonconstant _ Index).
Qed.
End Loaded.
End AguaLPendingTempListScratchArithmetic.
