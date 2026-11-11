(** The external memory frame survives unrestricted source heaps. Heap
    restriction is internal and changes neither the concrete state nor the
    frame retained for the sequential driver. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileProgram AguaLCompilerWF AguaLDeclaredHeap
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler
  AguaLMinimumTableCheck AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramCompilerFrame.
Import ListNotations X64Words X64 X64Layout AguaLCompileProgram AguaLCompilerWF AguaLDeclaredHeap
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler
  AguaLMinimumTableCheck AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramCompilerFrame.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLProgramHeapFrame.
Theorem compile_program_heap_frame_correct prog (h:Host prog) G p entry start fd fuel m vs sp original target P :
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> AguaL.nparams fd=entryArguments G ->
  minimumTableCheck (layoutTable G)=true -> (stackLow G+8<=stackHigh G)%nat ->
  (U (regs original RSI)<=Z.of_nat fuel)%Z -> OutsideLayout G P -> OutsideEntry G sp P ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.run p fuel entry vs m) (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Layout WF Lookup Code Input Memory Arity Minimum Room Fuel Outside EntryOutside.
  assert (Restricted:MemRel G (restrictHeap (layoutTable G) m) (dmem original))
    by (eapply heap_memrel; [apply restrict_equivalent|exact Memory]).
  eapply eventually_weaken with (P:=ReturnedWith G sp original target
    (AguaL.run p fuel entry vs (restrictHeap (layoutTable G) m)) (MemoryOn P (dmem original))).
  - intros state [Return Mask]; split; [eapply heap_returned; [apply restricted_run_eq,WF|exact Return]|exact Mask].
  - eapply compile_program_frame_correct; try eassumption.
    + apply restrict_declared.
    + eapply minimum_table_check_sound; eassumption.
Qed.
Print Assumptions compile_program_heap_frame_correct.
End AguaLProgramHeapFrame.
