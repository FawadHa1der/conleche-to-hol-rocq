(** All ca_setup guard outcomes: a real call either executes the original
    heap program or returns status1 through the actual decline RET. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiStub AguaLAbiInitialHeap AguaLAbiCall
  AguaLAbiCallBounds AguaLAbiDeclineReturn AguaLAbiProgram.
Import ListNotations X64Words X64 X64Layout AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiStub AguaLAbiInitialHeap AguaLAbiCall
  AguaLAbiCallBounds AguaLAbiDeclineReturn AguaLAbiProgram.
Unset Implicit Arguments.
Module AguaLAbiTotal.
Local Opaque Nat.pow abiNeed abiFuelM.
Theorem abi_program_total program (h:Host program) t p entry fd setupSite programSite
    base size inputPointer pinPointer sp input pins target original :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size inputPointer pinPointer sp input pins target original ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run p abiFuelM entry [] (initialHeap t input pins)))
    (State original (labels (hostExecutable h) abiSetupLabel)).
Proof.
  intros Check IO WF Lookup Arity Minimum SetupCode ProgramCode Call.
  destruct (setup_fits_dec t original) as [Fits|Bad].
  - destruct (abi_fits_call t _ _ _ _ _ _ _ _ _ Check Call Fits) as [Need [InputBound PinBound]].
    eapply abi_program_correct; eassumption.
  - eapply setup_decline_at_label; [exact SetupCode|exact Bad|exact (call_stack Call)|].
    rewrite (call_stack Call); exact (call_return Call).
Qed.
Print Assumptions abi_program_total.
End AguaLAbiTotal.
