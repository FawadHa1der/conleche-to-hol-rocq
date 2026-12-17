(** The callable form of the compiler theorem for an arbitrary heap and
    an inlined program. The four exit conditions refer to live physical
    registers and memory. The image is retained on every exit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64CodeOverlay X64LoadedExecution
  X64DecodeChecker X64NumericExecution X64ExecutionBound X64AbiMemRelHidden
  X64NumericInternalCall X64InternalExit
  AguaL AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLCompileProgram
  AguaLTable AguaLCompilerWF AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLNoCallFunctionComplete AguaLMinimumTableCheck
  AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLInlineRun.
Import X64Words X64 X64Layout X64CodeOverlay X64LoadedExecution X64DecodeChecker
  X64NumericExecution X64ExecutionBound X64AbiMemRelHidden X64NumericInternalCall
  X64InternalExit AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees
  AguaLCompileProgram AguaLTable AguaLCompilerWF AguaLWFCalleeEntry AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalFrame AguaLNoCallFunctionComplete AguaLMinimumTableCheck
  AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLInlineRun.
Open Scope string_scope.
Unset Implicit Arguments.
Module X64InternalCompiler.

Theorem physical_internal_call prog (h : Host prog) G p entry start fuel f fd
    m d vs target image fault abort exhausted source :
  let t := layoutTable G in
  let stacks := stackTable entry p in
  let c := functionContext (projectTable t) (nres t) (resultsTable p) stacks f fd in
  let e := hostExecutable h in
  LayoutOk G -> programWF t p = true -> Segment prog start (compileProgram t p entry) ->
  AguaL.lookup p f = Some fd -> minimumTableCheck t = true ->
  RunRef source (AguaL.run p fuel f vs m) ->
  labels e "ca_error" = fault -> labels e "ca_abort" = abort ->
  labels e "ca_exhausted" = exhausted ->
  ImageEncoding image (checkerDecode e) e -> LoadedImage image (dmem d) ->
  LayoutApart image G -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> FrameBounds G d 0 ->
  List.length vs = AguaL.nparams fd -> (AguaL.nparams fd <= List.length argRegs)%nat ->
  IncomingABI fd vs d -> UncheckedSpace G c stacks f fd d ->
  (U (regs d R14) < Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP) = Some (U target) ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (labels e (functionLabel f))) bits = Some (final,rest) /\
    LoadedImage image (dmem (machine final)) /\
    InternalExit G c d target fault abort exhausted source final.
Proof.
  intros t stacks c e Layout WF Code Lookup Checked Ref Fault Abort Empty Encoding
    Loaded Apart Memory Table Bounds Count Short Args Space Fuel Return.
  pose (small := restrictHeap t m).
  assert (Restricted : MemRel G small (dmem d)).
  { exact (@heap_memrel G m small _ (@restrict_equivalent t m) Memory). }
  pose proof (@minimum_table_check_sound G small _ (AguaL.localsInit vs)
    Checked Layout Restricted) as Minimum.
  pose proof (stop_at_exit prog h G c (hidden image d) target fault abort exhausted
    p fuel f fd vs small Fault Abort Empty Lookup) as Stops.
  destruct (internal_call prog h G p entry start fuel f fd small d vs target image
    Layout WF Code Lookup Encoding Loaded Apart Restricted (@restrict_declared t m)
    Minimum Table Bounds Count Short Args Space Fuel Return _ Stops) as [bound Exec].
  exists bound. intro bits.
  destruct (Exec bits) as [steps [final [rest [Limit [Drive [s [At Frame]]]]]]].
  exists steps,final,rest. split; [exact Limit|]. split; [exact Drive|]. split.
  - exact (overlay_loaded image (dmem (machine s)) (dmem (machine final))
      (proj2 (proj2 (proj2 (proj2 Frame))))).
  - pose proof (exit_overlay image G c (hidden image d) d target fault abort exhausted
      _ s final (hidden_overlay image d Loaded) Frame At) as Physical.
    exact (exit_source G c d target fault abort exhausted _ _ source final
      (@restricted_run_eq t p fuel f vs m WF) Ref Physical).
Qed.
End X64InternalCompiler.
Print Assumptions X64InternalCompiler.physical_internal_call.
