(** Locate a tagged error at check_a or inside the pending loop.
    In the second case the marker, pending count, header and each
    preceding successful iteration come from one execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLAbiLayout AguaLAbiSequential
  AguaLDriverSource AguaLDriverErrorObservation AguaLDriverPhases AguaLAbortClass AguaLDriverAbortClass
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver AguaLPendingRange
  AguaLPendingAbortRange AguaLPendingAbortItem AguaCheckerSourceProgram AguaLNumericChecker.
Import ListNotations X64Words X64 AguaLAbiLayout AguaLDriverSource AguaLDriverErrorObservation
  AguaLDriverPhases AguaLAbortClass AguaLDriverAbortClass AguaLPendingMarker AguaLPendingPhaseB
  AguaLPendingDriver AguaLPendingRange AguaLNumericChecker.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingFailure.

Definition PendingAbort m count code :=
  exists fuel header,
    abiFuelM = Datatypes.S fuel /\
    AguaL.ld64 m (AguaL.tier0 240) (W 3) = AguaL.Ok header /\
    AguaL.invoke AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram fuel)
      "check_pending_go" [W 0;count;header] (pendingState m count) =
        AguaL.Error (AguaL.Aborted code).

Local Opaque AguaCheckerSourceProgram abiFuelM.
Lemma header_read m e :
  AguaL.ld64 m (AguaL.tier0 240) (W 3) = AguaL.Error e -> e = AguaL.OutOfBounds.
Proof.
  unfold AguaL.ld64, AguaL.checked.
  destruct (AguaL.getZ (AguaL.words m (AguaL.tier0 240)) (U (W 3)));
    intro Result; [discriminate|injection Result as Same; symmetry; exact Same].
Qed.

Lemma phaseB_abort m count code :
  pending m count ->
  (phaseB count m = AguaL.Error (AguaL.Aborted code) <-> PendingAbort m count code).
Proof.
  intros [Read _]. unfold phaseB, PendingAbort. split.
  - destruct abiFuelM as [|fuel] eqn:Fuel.
    + unfold AguaL.run, AguaL.invoke. rewrite check_b_lookup. discriminate.
    + rewrite phaseB_result by exact Read.
      destruct (AguaL.ld64 m (AguaL.tier0 240) (W 3)) as [header|err] eqn:Tag.
      * cbn [AguaL.bind].
        destruct (AguaL.invoke AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram fuel)
          "check_pending_go" [W 0;count;header] (pendingState m count)) as [reply|err] eqn:Call;
          cbn [AguaL.bind]; intro Result; [discriminate|].
        injection Result as Same. subst err.
        exists fuel,header. repeat split; assumption.
      * pose proof (header_read _ _ Tag) as Bounds. subst err. discriminate.
  - intros (fuel & header & Fuel & Tag & Call).
    rewrite Fuel, phaseB_result by exact Read.
    rewrite Tag. cbn [AguaL.bind]. rewrite Call. reflexivity.
Qed.

Definition Path input pins code :=
  phaseA input pins = AguaL.Error (AguaL.Aborted code) \/
  exists m count, Handoff input pins m count /\ PendingAbort m count code.

Local Opaque phaseA phaseB U W marker.
Theorem abort_iff input pins code :
  phases input pins = AguaL.Error (AguaL.Aborted code) <-> Path input pins code.
Proof.
  split.
  - intro Run. unfold Path.
    destruct (phaseA input pins) as [[vs m]|err] eqn:First.
    + destruct (classified _ _ _ _ First) as [Rejected|[Inst (n & Count & Word)]].
      * subst vs. unfold phases in Run. rewrite First in Run. cbn [DriverResult hd] in Run.
        rewrite one_low in Run. discriminate.
      * subst vs. assert (Hand : Handoff input pins m n)
          by exact (conj First (conj Inst Count)).
        rewrite (forwarded _ _ _ _ Hand) in Run. right. exists m,n.
        exact (conj Hand (proj1 (phaseB_abort m n code Count) Run)).
    + unfold phases in Run. rewrite First in Run. left. exact Run.
  - intros [First|(m & n & Hand & Failure)].
    + unfold phases. rewrite First. reflexivity.
    + rewrite (forwarded _ _ _ _ Hand).
      exact (proj2 (phaseB_abort m n code (proj2 (proj2 Hand))) Failure).
Qed.

Definition FailingItem input pins code :=
  exists m count fuel header i k start,
    Handoff input pins m count /\
    abiFuelM = Datatypes.S fuel /\
    AguaL.ld64 m (AguaL.tier0 240) (W 3) = AguaL.Ok header /\
    AguaL.invoke AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram fuel)
      "check_pending_go" [W 0;count;header] (pendingState m count) =
        AguaL.Error (AguaL.Aborted code) /\
    Z.of_nat i < U count /\
    Z.of_nat i < 4611686018427387904 /\
    (fuel = k + 2 * (i + 1))%nat /\
    Ordered header 0 i (AguaL.heap (pendingState m count)) (AguaL.heap start) /\
    AguaL.invoke AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram k)
      "check_pending" [W (Z.of_nat i);header] start = AguaL.Error (AguaL.Aborted code) /\
    AguaLPendingAbortItem.FailedGroup k (W (Z.of_nat i)) header (AguaL.heap start) code.

Definition Tagged input pins code :=
  Listed code /\
  (checker_error_tag code = W 1 \/ checker_error_tag code = W 2) /\
  (phaseA input pins = AguaL.Error (AguaL.Aborted code) \/ FailingItem input pins code).

Lemma locate input pins code :
  ErrorReport input pins code -> checker_error_tag code <> W 0 ->
  Tagged input pins code.
Proof.
  intros [Table Result] Nonzero. destruct (Result Nonzero) as [Class Run].
  split; [exact Table|]. split; [exact Class|].
  destruct (proj1 (abort_iff _ _ _) Run)
    as [First|(m & n & Hand & fuel & header & Fuel & Read & Call)].
  - left. exact First.
  - right. rewrite <- same_class in Nonzero.
    destruct (AguaLPendingAbortRange.complete _ _ _ _ _ Nonzero Call)
      as (i & k & start & Inside & Guard & Depth & Prior & Failure).
    pose proof (AguaLPendingAbortItem.check_failure _ _ _ _ _ Nonzero Failure) as Group.
    exists m,n,fuel,header,i,k,start.
    exact (conj Hand (conj Fuel (conj Read (conj Call
      (conj Inside (conj Guard (conj Depth (conj Prior (conj Failure Group))))))))).
Qed.

Theorem return_tagged bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  regs (machine s) RDX = W 2 -> checker_error_tag (regs (machine s) RAX) <> W 0 ->
  Tagged input pins (regs (machine s) RAX).
Proof.
  intros Return Status. exact (locate input pins _
    (return_report _ _ _ _ _ _ _ _ _ _ _ Return Status)).
Qed.

End AguaLPendingFailure.
Print Assumptions AguaLPendingFailure.abort_iff.
Print Assumptions AguaLPendingFailure.return_tagged.
