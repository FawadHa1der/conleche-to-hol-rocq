(** Whole-program compilation no longer requires undeclared arrays to be
    empty. The finite heap restriction is internal to the proof and the
    returned outcome refers to the original source heap and exact run. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileProgram AguaLCompilerWF AguaLDeclaredHeap
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler
  AguaLMinimumTableCheck AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome.
Import ListNotations X64Words X64 X64Layout AguaLCompileProgram AguaLCompilerWF AguaLDeclaredHeap
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler
  AguaLMinimumTableCheck AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLProgramHeapCompiler.
Theorem compile_program_heap_correct prog (h:Host prog) G p entry start fd fuel m vs sp original target :
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> AguaL.nparams fd=entryArguments G ->
  minimumTableCheck (layoutTable G)=true -> (stackLow G+8<=stackHigh G)%nat ->
  (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run p fuel entry vs m))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Layout WF Lookup Code Input Memory Arity Minimum Room Fuel.
  assert (Restricted:MemRel G (restrictHeap (layoutTable G) m) (dmem original))
    by (eapply heap_memrel; [apply restrict_equivalent|exact Memory]).
  eapply heap_eventually_returned; [apply restricted_run_eq,WF|].
  eapply compile_program_correct; try eassumption.
  - apply restrict_declared.
  - eapply minimum_table_check_sound; eassumption.
Qed.
Print Assumptions compile_program_heap_correct.
End AguaLProgramHeapCompiler.
