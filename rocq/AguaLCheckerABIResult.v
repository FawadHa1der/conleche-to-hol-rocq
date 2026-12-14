(** The driver observation in ConAgua/Final/DrvAbi.lean specialized to
    the pinned checker. The registers are those observed at ca_start and
    at return to the caller. This is the staged L boundary. No high-level
    checker result is assumed or identified with a driver word. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLPhysicalLayout AguaLAbiCall
  AguaLTrampolineExit AguaLDriverSuccess AguaLStatementContract AguaLCheckerGuarded
  AguaLNumericChecker AguaLDriverErrorObservation AguaCheckerCompleteDriverExecution
  AguaCheckerDriverAcceptance.
Import X64Words X64 AguaLPhysicalLayout AguaLAbiCall AguaLTrampolineExit
  AguaLDriverSuccess AguaLStatementContract AguaLCheckerGuarded AguaLNumericChecker
  AguaLDriverErrorObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckerABIResult.

Definition RegsRestored initial final :=
  U (regs final RSP) = U (regs initial RSP) + 8 /\
  regs final RBP = regs initial RBP /\ regs final R14 = regs initial R14 /\
  regs final R15 = regs initial R15 /\ regs final RBX = regs initial RBX /\
  regs final R12 = regs initial R12 /\ regs final R13 = regs initial R13.

Definition DrvAccepts input pins :=
  Z.of_nat (List.length input) < halfModulus /\
  Z.of_nat (List.length pins) < halfModulus /\
  CheckerDriverSourceAccepts input pins.

Definition DrvErr input pins k :=
  Z.of_nat (List.length input) < halfModulus /\
  Z.of_nat (List.length pins) < halfModulus /\
  ((exists e, checkerDriverFirst input pins = AguaL.Error e /\ errorCode e = k) \/
   (exists vs m, checkerDriverFirst input pins = AguaL.Ok (vs,m) /\
     halfModulus <= U (hd (W 0) vs) /\
     exists e, checkerDriverSecond (sub (hd (W 0) vs) (W halfModulus)) m = AguaL.Error e /\
       errorCode e = k)).

Definition DriverOutcome initial target input pins s :=
  pc s = target /\ RegsRestored initial (machine s) /\
  (regs (machine s) RDX = W 0 -> regs (machine s) RAX = checkerAccept -> DrvAccepts input pins) /\
  (regs (machine s) RDX = W 2 -> DrvErr input pins (regs (machine s) RAX)).

Lemma restored G sp initial r d :
  regs initial RSP = address sp -> Z.of_nat (sp + 8) < wordModulus ->
  Returned G sp initial r d -> RegsRestored initial d.
Proof.
  intros Start Fit [Stack V15 BX V12 V13 V14 BP _].
  split.
  - rewrite Stack, Start, !address_value by lia. lia.
  - repeat split; assumption.
Qed.

Theorem driver_outcome bias base size ip pp sp input pins initial target s :
  AbiCall base size ip pp sp input pins target initial ->
  CheckerReturn bias base size ip pp sp input pins initial target s ->
  DriverOutcome initial target input pins s.
Proof.
  intros Call Return.
  destruct (proj1 Return) as [_ [[PC ReturnedCall] [Accepted Fits]]].
  split; [exact PC|]. split.
  - exact (restored _ _ _ _ _ (call_stack Call) (call_stack_fit Call) ReturnedCall).
  - split.
    + intros Status Word. destruct (Fits ltac:(rewrite Status; exact (proj1 driver_status_distinct)))
        as [_ [Input Pins]].
      exact (conj Input (conj Pins (Accepted Status Word))).
    + intro Status.
      destruct (proj1 (checker_return_error bias base size ip pp sp input pins initial target s
        (regs (machine s) RAX) Return) (conj Status eq_refl)) as [Active (e & Phase & _ & Code)].
      destruct (Fits Active) as [_ [Input Pins]].
      split; [exact Input|]. split; [exact Pins|].
      destruct Phase as [First|(vs & m & First & Marked & Second)].
      * left. exists e. exact (conj First Code).
      * right. exists vs,m. split; [exact First|]. split; [exact Marked|].
        exists e. exact (conj Second Code).
Qed.

End AguaLCheckerABIResult.
Print Assumptions AguaLCheckerABIResult.driver_outcome.
