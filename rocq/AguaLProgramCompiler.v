(** Complete generic program compilation through the actual entry
    trampoline, recursive CALL/loop/body code, all status paths, and RET.
    Remaining specialization obligations are the concrete layout/input,
    staged checker program, and emitter/loader artifact correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineLayout AguaLTrampolineExit AguaLTrampolineExecute.
Import ListNotations X64Words X64 X64Layout X64Hoare AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineLayout AguaLTrampolineExit AguaLTrampolineExecute.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLProgramCompiler.
Theorem compile_program_correct prog (h:Host prog) G p entry start fd fuel m vs sp original target :
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> AguaL.nparams fd=entryArguments G ->
  DeclaredHeap (layoutTable G) m -> MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run p fuel entry vs m))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros L WF Lookup Whole Input Memory Arity Domain Minimum Room Fuel.
  assert (Segs:TrampolineSegments prog (layoutTable G) entry (resultOf (resultsTable p) (nres (layoutTable G)) entry)
    (AguaL.nparams fd) start).
  { apply trampoline_segments; unfold compileProgram,compileProgramTables in Whole.
    rewrite (@entry_params_lookup p entry fd Lookup) in Whole; eapply segment_app_left,Whole. }
  rewrite (@trampoline_entry_label prog h (layoutTable G) entry _ (AguaL.nparams fd) start Segs).
  eapply (@entering_correct G fd vs sp target original m L Arity Input Memory prog h (start+1) original);
    [exact (segment_entering Segs)|reflexivity|].
  intros d Entry; eapply trampoline_execute; eassumption.
Qed.
Print Assumptions compile_program_correct.
End AguaLProgramCompiler.
