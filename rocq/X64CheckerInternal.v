(** Reuse the pinned checker program, WF proof, inlining pass, code
    segment and rebased ELF decoding for every register-argument call.
    Only the function lookup and the live call-site facts vary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CodeOverlay
  X64ExecutionBound X64NumericExecution X64AbiMemRelHidden X64InternalExit
  X64InternalImage X64InternalCompiler X64Artifact
  AguaL AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees
  AguaLTable AguaLCompilerWF AguaLMinimumTableCheck AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLNoCallFunctionComplete
  AguaCheckerTable AguaCheckerWF AguaCheckerArtifactLink AguaCheckerInlineProgram
  AguaCheckerSourceProgram AguaCheckerInlinedProgram.
Import X64Words X64 X64Parse X64Layout X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64InternalCompiler AguaLCompileContext AguaLCompileFunction AguaLCompileProgram
  AguaLFunctionTrees AguaLTable AguaLCompilerWF AguaLMinimumTableCheck
  AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame
  AguaLNoCallFunctionComplete.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckerInternal.
Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram checkerFile.

Definition checkerStacks := stackTable "check" AguaCheckerInlinedProgram.
Definition checkerContext G f fd :=
  functionContext (projectTable (layoutTable G)) (nres (layoutTable G))
    (resultsTable AguaCheckerInlinedProgram) checkerStacks f fd.
Definition CheckerExit b G f fd d target fuel vs m final :=
  LoadedImage (checkerImage b) (dmem (machine final)) /\
  InternalExit G (checkerContext G f fd) d target
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538))
    (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) f vs m) final.

Theorem checker_internal_call b G f fd d target fuel vs m :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  AguaL.lookup AguaCheckerInlinedProgram f = Some fd ->
  LoadedImage (checkerImage b) (dmem d) -> LayoutApart (checkerImage b) G ->
  MemRel G m (dmem d) -> U (regs d R15) = Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 ->
  List.length vs = AguaL.nparams fd -> (AguaL.nparams fd <= List.length argRegs)%nat ->
  IncomingABI fd vs d -> UncheckedSpace G (checkerContext G f fd) checkerStacks f fd d ->
  U (regs d R14) < Z.of_nat fuel -> load 8 (dmem d) (regs d RSP) = Some (U target) ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (checkerLabel b (functionLabel f))) bits =
      Some (final,rest) /\
    CheckerExit b G f fd d target fuel vs m final.
Proof.
  intros Low High Layout Table Lookup Loaded Apart Memory Base Bounds Count Short
    Args Space Fuel Return.
  destruct (checker_host b Low High) as [h [Labels Encoding]].
  destruct checker_compiled_program_segment as [site Code].
  assert (WF : programWF (layoutTable G) AguaCheckerInlinedProgram = true).
  { rewrite Table. exact checker_program_wf. }
  assert (Minimum : minimumTableCheck (layoutTable G) = true).
  { rewrite Table. exact checker_minimum_valid. }
  rewrite <- Table in Code.
  unfold CheckerExit. rewrite <- Labels.
  refine (physical_internal_call (code checkerFile) h G AguaCheckerInlinedProgram
    "check" site fuel f fd m d vs target (checkerImage b)
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538))
    (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) f vs m)
    Layout WF Code Lookup Minimum (checker_inlined_run_ref fuel f vs m)
    _ _ _ Encoding Loaded Apart Memory Base Bounds Count Short Args Space Fuel Return).
  - rewrite Labels. exact (error_pc b).
  - rewrite Labels. exact (abort_pc b).
  - rewrite Labels. exact (exhausted_pc b).
Qed.
End X64CheckerInternal.
Print Assumptions X64CheckerInternal.checker_internal_call.
