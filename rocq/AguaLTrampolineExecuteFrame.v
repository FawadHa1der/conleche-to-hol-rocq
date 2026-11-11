(** The full recursive CALL and trampoline retain external selected bytes.
    Every branch uses its actual physical post; no external frame or callee
    execution is postulated. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64CallHoare AguaL AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryCall AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineLayout AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineCaller
  AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineContinuations AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineErrorFrame AguaLTrampolineContinuationFrame.
Import ListNotations X64Words X64 X64Layout X64CallHoare AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryCall AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineLayout AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineCaller
  AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineContinuations AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineErrorFrame AguaLTrampolineContinuationFrame.
Set Implicit Arguments.
Module AguaLTrampolineExecuteFrame.
Local Opaque callState burned.
Theorem trampoline_execute_frame prog (h:Host prog) G p entry start fd fuel m vs sp original target d P before :
  let count:=resultOf (resultsTable p) (nres (layoutTable G)) entry in
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineSegments prog (layoutTable G) entry count (AguaL.nparams fd) start ->
  TrampolineInput G vs sp target original -> AguaL.nparams fd=entryArguments G ->
  DeclaredHeap (layoutTable G) m -> MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Entered G fd vs sp original target m d -> OutsideLayout G P -> MemoryOn P before (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.run p fuel entry vs m) (MemoryOn P before))
    (State d (addrOf h (burnSite (layoutTable G) (AguaL.nparams fd) start))).
Proof.
  intros count L WF Lookup Whole Segs Input Arity Domain Minimum Room Fuel Entry Outside Mask.
  pose proof (@status_layout prog h entry (callSite (layoutTable G) (AguaL.nparams fd) start) (segment_status Segs)) as Status.
  pose proof (@success_layout prog h (layoutTable G) entry count (successSite (layoutTable G) (AguaL.nparams fd) start) (segment_success Segs)) as Success.
  pose proof (segment_finish Segs) as Finish.
  assert (Table:U (regs (burned d) R15)=Z.of_nat (tableAddress G)).
  { rewrite burned_frame by discriminate; eapply entered_table_value; eassumption. }
  assert (Stack:U (regs (burned d) RSP)=Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate; eapply entered_stack_value; eassumption. }
  assert (Saved:CallerSaved G sp original target (burned d)).
  { apply burned_caller_saved; exact (entered_caller_saved Entry). }
  assert (MaskBurned:MemoryOn P before (dmem (burned d))).
  { rewrite burned_memory; exact Mask. }
  eapply burnFuel_correct; [exact (segment_burn Segs)|].
  destruct (Z.eqb (U (regs d R14)) 0) eqn:Zero.
  - eapply exhausted_run_frame; [exact Arity|exact (input_stack_room Input)|exact Status|exact Finish|exact Saved|exact MaskBurned].
  - apply Z.eqb_neq in Zero; assert (Positive:(0<U (regs d R14))%Z) by (pose proof (U_range (regs d R14)); lia).
    replace (Datatypes.S (Datatypes.S (burnSite (layoutTable G) (AguaL.nparams fd) start))) with
      (callSite (layoutTable G) (AguaL.nparams fd) start) by (unfold callSite; lia).
    eapply (@entry_call_complete prog h G p entry start fd fuel m (burned d) vs
      (callSite (layoutTable G) (AguaL.nparams fd) start));
      [exact L|exact WF|exact Lookup|exact Whole|exact (status_call Status)| |exact Domain|exact Minimum|
       exact Table|exact Stack|exact Room| |exact Arity| | |].
    + rewrite burned_memory; exact (entered_memory Entry).
    + rewrite Arity; exact (input_count Input).
    + apply burned_entry_args,(entered_args Entry).
    + eapply entered_burned_fuel; eassumption.
    + replace (Datatypes.S (callSite (layoutTable G) (AguaL.nparams fd) start)) with
        (callSite (layoutTable G) (AguaL.nparams fd) start+1)%nat by lia.
      eapply trampoline_continuations_frame; [exact L|exact WF|exact Lookup|exact Arity|exact Input|exact Status|exact Success|exact Finish| | | |exact Outside|].
      * eapply caller_saved_call; [exact Input|exact Stack|exact Room|exact Saved].
      * rewrite call_register by discriminate; exact Table.
      * apply entry_call_top; assumption.
      * eapply memory_on_trans; [exact MaskBurned|].
        eapply memory_on_gpost with (top:=stackHigh G); [exact Outside|lia|apply entry_call_post; assumption].
Qed.
Print Assumptions trampoline_execute_frame.
End AguaLTrampolineExecuteFrame.
