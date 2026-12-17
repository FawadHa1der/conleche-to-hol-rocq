(** The recursive compiler theorem at a named internal entry, followed by
    execution against current instruction bytes. The symbol table is used
    only to identify the starting address. The callee's four continuations,
    including exhaustion, are still required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64CodeOverlay
  X64LoadedExecution X64DecodeChecker X64NumericExecution X64ExecutionBound
  AguaL AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLCompileProgram
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLFunctionReturnContract
  AguaLFunctionSimulation AguaLNoCallFunctionComplete AguaLCompiledFunctions
  AguaLProgramFunctions X64AbiMemRelHidden.
Import X64Words X64 X64Layout X64Hoare X64CodeOverlay X64LoadedExecution
  X64DecodeChecker X64NumericExecution X64ExecutionBound
  AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLCompileProgram
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLFunctionReturnContract
  AguaLFunctionSimulation AguaLNoCallFunctionComplete AguaLCompiledFunctions
  AguaLProgramFunctions X64AbiMemRelHidden.
Unset Implicit Arguments.
Module X64NumericInternalCall.

Lemma incoming_hidden image fd vs d :
  (AguaL.nparams fd <= List.length argRegs)%nat ->
  IncomingABI fd vs d -> IncomingABI fd vs (hidden image d).
Proof.
  intros Short [Values Stack]. constructor.
  - rewrite (proj2 (Nat.leb_le _ _) Short) in Values |- *. exact Values.
  - exact Stack.
Qed.

Theorem internal_call prog (h : Host prog) G p entry start fuel f fd m d vs target image :
  let t := layoutTable G in
  let stacks := stackTable entry p in
  let c := functionContext (projectTable t) (nres t) (resultsTable p) stacks f fd in
  let e := hostExecutable h in
  LayoutOk G -> programWF t p = true -> Segment prog start (compileProgram t p entry) ->
  AguaL.lookup p f = Some fd ->
  ImageEncoding image (checkerDecode e) e -> LoadedImage image (dmem d) ->
  LayoutApart image G -> MemRel G m (dmem d) -> DeclaredHeap t m ->
  MinimumTable t (AguaL.State m (AguaL.localsInit vs)) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> FrameBounds G d 0 ->
  List.length vs = AguaL.nparams fd -> (AguaL.nparams fd <= List.length argRegs)%nat ->
  IncomingABI fd vs d -> UncheckedSpace G c stacks f fd d ->
  (U (regs d R14) < Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP) = Some (U target) ->
  forall K, FunctionExitConts G c 0 (hidden image d)
    (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (labels e (functionLabel f))) bits = Some (final,rest) /\
    Lifted image K final.
Proof.
  intros t stacks c e Layout WF Code Lookup Encoding Loaded Apart Memory Domain Minimum
    Table Bounds Count Short Args Space Fuel Return K Exits.
  pose proof (@program_functions prog h G p entry start fuel Layout WF Code) as Functions.
  unfold compileProgram, compileProgramTables in Code.
  destruct (@compiled_function_lookup p (projectTable t) (nres t) (resultsTable p) stacks
    prog _ f fd Lookup (@segment_app_right prog start _ _ Code)) as [site Body].
  assert (Entry : labels e (functionLabel f) = addrOf h site).
  { apply (@labelAt prog h site (functionLabel f)). eapply segment_head. exact Body. }
  rewrite Entry. apply terminates_execution.
  refine (numeric_execution e (Lifted image K) _ _ _ (fun _ H => H)).
  refine (loaded_from_hidden image (checkerDecode e) e K _ d _ Encoding Loaded _ _).
  - intros x y Post Overlay. exists x. exact (conj Post Overlay).
  - refine (Functions f fd Lookup m (hidden image d) vs target
      (memrel_hidden image G m d Apart Memory) Domain Minimum Table Bounds Count
      (incoming_hidden image fd vs d Short Args) Space Fuel _ site K Body Exits).
    exact (eq_trans (return_hidden image G d Apart Bounds) Return).
Qed.
End X64NumericInternalCall.
Print Assumptions X64NumericInternalCall.internal_call.
