(** checkOriginal has four more steps of source interpreter depth
    than checkerDriverFirst. This file relates those computations by
    RunRef and accounts for exhaustion of the shorter one. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RomPairRun X64FrontRejectSource
  AguaL AguaLInlineRun AguaLRunFuelRef AguaLAbiLayout AguaLCheckLoadedCapacity
  AguaLDriverSource AguaLDriverObservation AguaCheckerSourceProgram
  AguaCheckerCallExecution AguaCheckerCompleteDriverExecution.
Import X64Words X64 X64RomPairRun X64FrontRejectSource
  AguaLInlineRun AguaLRunFuelRef AguaLAbiLayout AguaLCheckLoadedCapacity
  AguaLDriverSource AguaLDriverObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAFuel.
Local Opaque AguaL.run abiFuelM abiFuel AguaCheckerSourceProgram.

Lemma source_depth :
  Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S secondDepth))) =
    (4 + abiFuel)%nat.
Proof. unfold secondDepth. rewrite checker_source_fuel. reflexivity. Qed.

Theorem source_ref input pins :
  RunRef (checkOriginal input pins) (checkerDriverFirst input pins).
Proof.
  unfold checkOriginal, checkerDriverFirst, AguaLCheckLoadedCapacity.loaded.
  rewrite source_depth. apply AguaLRunFuelRef.run_more.
  assert (More : forall n, (n <= 4+n)%nat) by (intros; lia).
  exact (More abiFuel).
Qed.

Local Opaque checkOriginal checkerDriverFirst checkerDriverSecond.
Lemma source_cases input pins :
  checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
  (checkerDriverFirst input pins <> AguaL.Error AguaL.OutOfFuel /\
   checkerDriverFirst input pins = checkOriginal input pins).
Proof.
  pose proof (source_ref input pins) as Ref.
  revert Ref. destruct (checkerDriverFirst input pins) as [success|err]; intro Ref.
  - right. split; [discriminate|symmetry; exact Ref].
  - destruct err; [left; reflexivity| | |].
    all: right; split; [discriminate|symmetry; exact Ref].
Qed.

Lemma source_exhausted input pins d :
  SourceReply (checkerDriverResult input pins) d ->
  checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel ->
  regs d RDX = W 1.
Proof.
  intros Reply Fuel. unfold checkerDriverResult in Reply. rewrite Fuel in Reply.
  change (SourceReply (AguaL.Error AguaL.OutOfFuel) d) in Reply.
  destruct Reply as [Resource|[[_ (vs & m & Run & _)]|[_ (e & Run & NotFuel & _)]]].
  - exact Resource.
  - discriminate Run.
  - injection Run as Same. subst e. exfalso. apply NotFuel. reflexivity.
Qed.

Theorem active_first input pins d :
  SourceReply (checkerDriverResult input pins) d -> regs d RDX <> W 1 ->
  checkerDriverFirst input pins <> AguaL.Error AguaL.OutOfFuel /\
  checkerDriverFirst input pins = checkOriginal input pins.
Proof.
  intros Reply Active. destruct (source_cases input pins) as [Fuel|Same].
  - exfalso. exact (Active (source_exhausted input pins d Reply Fuel)).
  - exact Same.
Qed.
End X64CheckAFuel.
