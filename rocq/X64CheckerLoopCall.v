(** One physical run with two specifications. First retain the exact
    inlined result of the recursive compiler proof. Then transport that
    same exit to the pre-inlining program with its extra fuel unit.
    A machine exhaustion exit has no interpreter-result obligation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CodeOverlay
  X64ExecutionBound X64NumericExecution X64AbiMemRelHidden X64InternalExit
  X64InternalImage X64InternalCompiler X64CheckerInternal X64Artifact
  AguaL AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees
  AguaLTable AguaLCompilerWF AguaLMinimumTableCheck AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLNoCallFunctionComplete
  AguaLInlineRun AguaLHeapRestriction AguaCheckerTable AguaCheckerWF
  AguaCheckerArtifactLink AguaCheckerInlineProgram AguaCheckerSourceProgram AguaCheckerInlinedProgram.
Import X64Words X64 X64Parse X64Layout X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64InternalCompiler X64CheckerInternal AguaLCompileContext AguaLCompileFunction
  AguaLCompileProgram AguaLFunctionTrees AguaLTable AguaLCompilerWF AguaLMinimumTableCheck
  AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame
  AguaLNoCallFunctionComplete AguaLInlineRun AguaLHeapRestriction.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckerLoopCall.
Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram checkerFile.

Definition InlinedExit b G f fd d target fuel vs m final :=
  InternalExit G (checkerContext G f fd) d target
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538))
    (AguaL.run AguaCheckerInlinedProgram fuel f vs m) final.

Local Lemma equal_run t r : RunEq t r r.
Proof. destruct r as [[values m]|err]; [split; [reflexivity|apply heap_eq_refl]|reflexivity]. Qed.

Lemma original_exit b G f fd d target fuel vs m final :
  LoadedImage (checkerImage b) (dmem (machine final)) ->
  InlinedExit b G f fd d target fuel vs m final ->
  CheckerExit b G f fd d target fuel vs m final.
Proof.
  intros Image Exit. split; [exact Image|].
  exact (exit_source G (checkerContext G f fd) d target
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538))
    (AguaL.run AguaCheckerInlinedProgram fuel f vs m)
    (AguaL.run AguaCheckerInlinedProgram fuel f vs m)
    (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) f vs m) final
    (equal_run _ _) (checker_inlined_run_ref fuel f vs m) Exit).
Qed.

Theorem checker_loop_call b G f fd d target fuel vs m :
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
    InlinedExit b G f fd d target fuel vs m final /\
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
  pose (r := AguaL.run AguaCheckerInlinedProgram fuel f vs m).
  destruct (physical_internal_call (code checkerFile) h G AguaCheckerInlinedProgram
    "check" site fuel f fd m d vs target (checkerImage b)
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538)) r
    Layout WF Code Lookup Minimum (@run_ref_refl _ r)
    ltac:(rewrite Labels; exact (error_pc b))
    ltac:(rewrite Labels; exact (abort_pc b))
    ltac:(rewrite Labels; exact (exhausted_pc b))
    Encoding Loaded Apart Memory Base Bounds Count Short Args Space Fuel Return) as [limit Run].
  exists limit. intro bits.
  destruct (Run bits) as [steps [final [rest [Bound [Trace [Image Exit]]]]]].
  exists steps,final,rest. split; [exact Bound|]. split.
  - rewrite <- Labels. exact Trace.
  - split; [exact Exit|].
    exact (original_exit b G f fd d target fuel vs m final Image Exit).
Qed.
End X64CheckerLoopCall.
Print Assumptions X64CheckerLoopCall.original_exit X64CheckerLoopCall.checker_loop_call.
