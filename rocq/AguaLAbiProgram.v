(** Real setup-to-compiled-program execution. All trampoline memory/frame
    premises are derived from the physical external ABI call. The source run
    uses the original unrestricted loader heap and the actual fixed fuel. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLProgramHeapCompiler
  AguaLAbiLayout AguaLAbiHead AguaLAbiStub AguaLAbiEntry AguaLAbiSetup AguaLAbiWordLimits AguaLAbiInitialHeap
  AguaLAbiCall AguaLAbiTrampolineInput AguaLAbiReturned.
Import ListNotations X64Words X64 X64Layout AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLProgramHeapCompiler
  AguaLAbiLayout AguaLAbiHead AguaLAbiStub AguaLAbiEntry AguaLAbiSetup AguaLAbiWordLimits AguaLAbiInitialHeap
  AguaLAbiCall AguaLAbiTrampolineInput AguaLAbiReturned.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiProgram.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem abi_stack_room t base input n pins np :
  (stackLow (abiLayout t base input n pins np)+8<=stackHigh (abiLayout t base input n pins np))%nat.
Proof. cbn [abiLayout stackLow stackHigh]; pose proof abi_stack_value; lia. Qed.
Theorem abi_program_correct program (h:Host program) t p entry fd setupSite programSite
    base size inputPointer pinPointer sp input pins target original :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed t<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run p abiFuelM entry [] (initialHeap t input pins)))
    (State original (labels (hostExecutable h) abiSetupLabel)).
Proof.
  intros Check IO WF Lookup Arity Minimum SetupCode ProgramCode Call Need InputBound PinBound.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  eapply abi_setup_at_label; [exact SetupCode|exact Check|exact IO| |exact Geometry|exact (call_registers Call)|
    exact (call_zero Call)|exact (call_input Call)|exact (call_pins Call)|].
  - eapply abi_call_fits; eassumption.
  - intros ready Entered.
    destruct (@setup_entered_fields t base inputPointer pinPointer input pins original ready (call_registers Call) Entered)
      as [Table [Fuel [Registers [Vectors [Layout [Memory [Descriptors Bytes]]]]]]].
    eapply eventually_weaken; [intros final Return; eapply returned_setup_caller; eassumption|].
    eapply compile_program_heap_correct; [exact Layout|exact WF|exact Lookup|exact ProgramCode| |exact Memory|exact Arity|exact Minimum|apply abi_stack_room|].
    + eapply abi_trampoline_input; eassumption.
    + rewrite Fuel,abi_fuel_unsigned; reflexivity.
Qed.
Print Assumptions abi_program_correct.
End AguaLAbiProgram.
