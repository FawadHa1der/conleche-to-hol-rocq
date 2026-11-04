(** The complete recursive compiler theorem applies to the function suffix
    of the exact compileProgram computation. At the external entry the
    actual stack table proves that no unchecked-space premise is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees
  AguaLCompileProgram AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLFunctionReturnContract AguaLFunctionSimulation
  AguaLCompilerMutual AguaLEntryStack AguaLCompiledFunctions.
Import X64Words X64 X64Layout X64Hoare AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees
  AguaLCompileProgram AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLFunctionReturnContract AguaLFunctionSimulation
  AguaLCompilerMutual AguaLEntryStack AguaLCompiledFunctions.
Set Implicit Arguments.
Module AguaLProgramFunctions.
Theorem program_functions prog (h:Host prog) G p entry start fuel : LayoutOk G -> programWF (layoutTable G) p=true ->
  Segment prog start (compileProgram (layoutTable G) p entry) -> FunctionSimAt h G p entry fuel.
Proof.
  intros L WF Code; eapply compiler_functions; [exact L|exact WF|].
  unfold compileProgram,compileProgramTables in Code; eapply segment_app_right; exact Code.
Qed.
Theorem program_entry_function prog (h:Host prog) G p entry start fuel fd m d vs target :
  let t:=layoutTable G in
  let c:=functionContext (projectTable t) (nres t) (resultsTable p) (stackTable entry p) entry fd in
  LayoutOk G -> programWF t p=true -> Segment prog start (compileProgram t p entry) -> AguaL.lookup p entry=Some fd ->
  MemRel G m (dmem d) -> DeclaredHeap t m -> MinimumTable t (AguaL.State m (AguaL.localsInit vs)) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d 0 -> List.length vs=AguaL.nparams fd -> IncomingABI fd vs d ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  forall K,FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  exists k,Segment prog k (compileFunction (projectTable t) (nres t) (resultsTable p) (stackTable entry p) entry fd) /\
    Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros t c L WF Code Lookup Memory Domain Minimum Table Bounds Count ABI Fuel Return K Conts.
  assert (Functions:FunctionSimAt h G p entry fuel) by (eapply program_functions; eassumption).
  unfold compileProgram,compileProgramTables in Code.
  destruct (@compiled_function_lookup p (projectTable t) (nres t) (resultsTable p) (stackTable entry p) prog _ entry fd Lookup
    (@segment_app_right prog start _ _ Code)) as [k Function].
  exists k; split; [exact Function|].
  eapply Functions; [exact Lookup|exact Memory|exact Domain|exact Minimum|exact Table|exact Bounds|exact Count|exact ABI|
    apply entry_unchecked_space|exact Fuel|exact Return|exact Function|exact Conts].
Qed.
Print Assumptions program_entry_function.
End AguaLProgramFunctions.
