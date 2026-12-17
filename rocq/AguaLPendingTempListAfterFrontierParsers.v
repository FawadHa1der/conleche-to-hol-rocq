(** The live and prelude parsers share the same cursor/count
    invariant. Export it at each helper invocation and at the append
    store itself. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceDirect AguaLPendingSliceCount AguaLPendingSliceStrings AguaLPendingSliceNumbers
  AguaLFrontNatDecCode AguaLPendingTempListAfterFrontierOffsets AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceCopies AguaLPendingSliceCount
  AguaLFrontNatDecCode AguaLPendingSliceStrings AguaLPendingTempListAfterFrontierOffsets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierParsers.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma decimal_one chunk k s :
  helpers chunk = true -> helper chunk = false -> Held 9 10 s ->
  Scope k (natDecIteration chunk "nat_mad") s.
Proof.
  intros Good Other Start. unfold natDecIteration,natDecCalculate.
  apply past;[reflexivity|reflexivity| |exact Start]. intros a A.
  apply past;[reflexivity|reflexivity| |exact A]. intros b B.
  apply past;[cbn [silent];rewrite Other;reflexivity| | |exact B].
  { unfold fixed,aside. cbn [controlSafeb]. rewrite Good. reflexivity. }
  intros c C. split;[apply pass_count;exact C|]. intros d Run.
  pose proof (unchanged 9 10
    (Call [8%nat] "nat_mad" [Var 2;Var 3;Var 7;Var 6]) eq_refl _ _ _ C Run) as D.
  split;[|intros;exact I]. unfold natDecAppend. split;[|exact I].
  apply past;[reflexivity|reflexivity| |exact D].
  intros e E. split;[apply at_count;exact E|intros;exact I].
Qed.
Lemma decimal chunk k s :
  helpers chunk = true -> helper chunk = false -> locals s 3 = W 0 ->
  Scope k (body (exactNatDec chunk "nat_mad")) s.
Proof.
  intros Good Other Zero.
  change (Scope k (setup 9 10 (Seq (Assign 4 (Var 0))
    (Seq (natDecLoop chunk "nat_mad") finish))) s).
  apply start;[exact Zero|].
  intros t T. apply past;[reflexivity|reflexivity| |exact T].
  intros u V. split;[|intros;apply quiet;reflexivity].
  exists (Held 9 10). split;[exact V|]. split;[exact (AguaLPendingSliceNumbers.digit _ Good)|].
  intros n v H _. exact (decimal_one _ _ _ Good Other H).
Qed.
Lemma escaped_one src classes esc k s :
  helpers esc = true -> helper esc = false -> Held 9 10 s ->
  Scope k (iterate src classes esc) s.
Proof.
  intros Good Other Start. unfold iterate.
  apply through;[reflexivity|apply copied| |exact Start]. intros a A.
  split;[|exact I]. apply past;[cbn [silent];rewrite Other;reflexivity| | |exact A].
  { unfold fixed,aside. cbn [controlSafeb]. rewrite Good. reflexivity. }
  intros b B. apply past;[reflexivity|reflexivity| |exact B]. intros c C.
  split;[unfold emit;apply pass_count;exact C|intros;apply quiet;reflexivity].
Qed.
Lemma escaped limit src classes esc k s :
  helpers esc = true -> helper esc = false -> locals s 3 = W 0 ->
  Scope k (quoted limit src classes esc) s.
Proof.
  intros Good Other Zero. unfold quoted.
  split;[apply quiet;reflexivity|]. intros a A.
  rewrite (AguaLPendingSliceSingle.stopped _ _ _ _ _ A).
  split;[apply quiet;reflexivity|]. intros b B.
  rewrite (AguaLPendingSliceSingle.stopped _ _ _ _ _ B).
  apply start;[exact Zero|].
  intros t T. apply past;[reflexivity|reflexivity| |exact T].
  intros u V. split;[|intros;apply quiet;reflexivity].
  exists (Held 9 10). split;[exact V|]. split;[exact (kept _ _ _ Good)|].
  intros n v H _. exact (escaped_one _ _ _ _ _ Good Other H).
Qed.
End AguaLPendingTempListAfterFrontierParsers.
Print Assumptions AguaLPendingTempListAfterFrontierParsers.decimal
  AguaLPendingTempListAfterFrontierParsers.escaped.
