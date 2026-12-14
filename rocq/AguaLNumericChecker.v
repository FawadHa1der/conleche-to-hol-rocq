(** Execution of the linked checker text in the scalar machine. The
    machine used in the conclusion takes just the current state. A
    resource decline remains possible. The source verdict refers to the
    original staged driver and still requires higher-level interpretation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64SizedHost
  X64TextImage X64ExecutionBound X64NumericExecution AguaLAbiCall
  AguaLLoadedDriver AguaLCheckerImage AguaLDriverObservation.
Import X64Words X64 X64SetupStoreBytes X64SizedHost X64TextImage
  X64ExecutionBound X64NumericExecution AguaLAbiCall AguaLLoadedDriver
  AguaLCheckerImage AguaLDriverObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNumericChecker.

Definition CheckerReturn bias base size ip pp sp input pins original target s :=
  PhysicalReturn (textImage (1500476 + bias) checkerText) base size ip pp sp input pins original target s /\
  BytesAt (dmem (machine s)) (W (1500476 + bias)) checkerText /\
  SourceVerdict input pins (machine s).

Theorem checker_terminates bias base size ip pp sp input pins target original :
  0 <= bias -> 2633170 + bias < wordModulus ->
  BytesAt (dmem original) (W (1500476 + bias)) checkerText ->
  TextApart (1500476 + bias) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  Terminates numericExecute (CheckerReturn bias base size ip pp sp input pins original target)
    (State original (W (1675062 + bias))).
Proof.
  intros Low High Text Apart Call.
  pose proof (checker_execution _ _ _ _ _ _ _ _ _ _ Low High Text Apart Call) as Run.
  refine (numeric_execution (sizedExecutable (1500476 + bias) checkerProgram) _ _ _ Run _).
  intros s Return. split; [exact Return|]. split.
  - refine (text_retained _ _ _ _ _ (proj1 Return)).
    + lia.
    + rewrite checker_extent. lia.
  - exact (driver_verdict _ _ _ _ _ _ _ _ _ (proj1 (proj2 Return))).
Qed.

Theorem checker_finite_execution bias base size ip pp sp input pins target original :
  0 <= bias -> 2633170 + bias < wordModulus ->
  BytesAt (dmem original) (W (1500476 + bias)) checkerText ->
  TextApart (1500476 + bias) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State original (W (1675062 + bias))) bits = Some (final,rest) /\
    CheckerReturn bias base size ip pp sp input pins original target final.
Proof.
  intros Low High Text Apart Call.
  exact (terminates_execution _ _ _
    (checker_terminates bias base size ip pp sp input pins target original Low High Text Apart Call)).
Qed.

End AguaLNumericChecker.
Print Assumptions AguaLNumericChecker.checker_terminates.
Print Assumptions AguaLNumericChecker.checker_finite_execution.
