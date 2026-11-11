(** Reconstruct every trampoline continuation while retaining external
    bytes. The frame follows from each concrete function post; callers do
    not assume a callee or final driver-memory refinement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64JumpHoare
  AguaL AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLFunctionAllocation AguaLTable
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLWFFunctionResults AguaLResultsContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLFunctionReturnContract
  AguaLTrampolineInput AguaLTrampolineCaller AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout
  AguaLTrampolineFinish AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineSuccessPath AguaLProgramRun AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineErrorFrame AguaLTrampolineSuccessFrame.
Import ListNotations X64Words X64 X64Layout X64Hoare X64JumpHoare
  AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLFunctionAllocation AguaLTable
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLWFFunctionResults AguaLResultsContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn AguaLStatementPost AguaLFunctionReturnContract
  AguaLTrampolineInput AguaLTrampolineCaller AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout
  AguaLTrampolineFinish AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineSuccessPath AguaLProgramRun AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineErrorFrame AguaLTrampolineSuccessFrame.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineContinuationFrame.
Theorem trampoline_continuations_frame prog (h:Host prog) G p entry fd np fuel m vs sp original target site okSite d P before :
  let count:=resultOf (resultsTable p) (nres (layoutTable G)) entry in
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) (stackTable entry p) entry fd in
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd -> np=entryArguments G ->
  TrampolineInput G vs sp target original -> StatusLayout h entry site -> SuccessLayout h (layoutTable G) entry count okSite ->
  Segment prog (site+11) (finishCode (layoutTable G) np) ->
  CallerSaved G sp original target d -> U (regs d R15)=Z.of_nat (tableAddress G) -> (frameTop d 0<=stackHigh G)%nat ->
  OutsideLayout G P -> MemoryOn P before (dmem d) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h (addrOf h (site+1))
    (ReturnedWith G sp original target (AguaL.run p fuel entry vs m) (MemoryOn P before)).
Proof.
  intros count c L WF Lookup Arity Input Status Success Finish Saved Table Top Outside Mask.
  assert (Count:count=statementResults (AguaL.body fd)).
  { unfold count; eapply results_table_lookup; eassumption. }
  assert (Bound:(count<=nres (layoutTable G))%nat).
  { rewrite Count; apply function_results_wf with (p:=p); eapply program_function_wf; eassumption. }
  constructor.
  - intros signal l' u Run Memory Post [Size Values].
    rewrite (@run_body_success p fuel entry fd vs m signal l' Lookup Run).
    assert (SavedU:CallerSaved G sp original target u).
    { eapply caller_saved_return; [exact Input|exact Top|exact Post|exact Saved]. }
    eapply (@jump_branch "ca_ok" (fun v=>v=u) prog h (site+1) u);
      [exact (status_ok_jump Status)|reflexivity|].
    intros v ->; eapply success_run_frame; [exact L|exact Arity|exact Input|exact Status|exact Success|exact Finish|exact SavedU|exact Memory| | | |exact Outside|].
    + rewrite (tp_table Post); exact Table.
    + change (List.length (AguaL.retVal signal)<=statementResults (AguaL.body fd))%nat in Size; lia.
    + intros j J; apply Values; change (j<statementResults (AguaL.body fd))%nat; lia.
    + eapply memory_on_trans; [exact Mask|eapply memory_on_tpost; eassumption].
  - intros e u Run Plain Post; rewrite (@run_body_error p fuel entry fd vs m e Lookup Run).
    eapply plain_error_run_frame; [exact Arity|exact (input_stack_room Input)|exact Status|exact Finish| |exact Plain|].
    + eapply caller_saved_post; [exact Input|exact Top|exact Post|exact Saved].
    + eapply memory_on_trans; [exact Mask|eapply memory_on_gpost; eassumption].
  - intros value u Run Post Value; rewrite (@run_body_error p fuel entry fd vs m (AguaL.Aborted value) Lookup Run).
    eapply aborted_run_frame; [exact Arity|exact (input_stack_room Input)|exact Status|exact Finish| |exact Value|].
    + eapply caller_saved_post; [exact Input|exact Top|exact Post|exact Saved].
    + eapply memory_on_trans; [exact Mask|eapply memory_on_gpost; eassumption].
  - intros u Post; eapply exhausted_run_frame; [exact Arity|exact (input_stack_room Input)|exact Status|exact Finish| |].
    + eapply caller_saved_post; [exact Input|exact Top|exact Post|exact Saved].
    + eapply memory_on_trans; [exact Mask|eapply memory_on_gpost; eassumption].
Qed.
Print Assumptions trampoline_continuations_frame.
End AguaLTrampolineContinuationFrame.
