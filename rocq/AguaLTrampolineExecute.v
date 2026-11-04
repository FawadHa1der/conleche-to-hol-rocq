(** Compose entry fuel, actual CALL, the fully recursive compiler, and all
    trampoline outcomes. Every function continuation is constructed here
    from emitted code; none is a premise of the resulting execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64CallHoare AguaL AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryCall AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineLayout AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineCaller
  AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineContinuations.
Import ListNotations X64Words X64 X64Layout X64CallHoare AguaLCompileProgram AguaLFunctionTrees AguaLTable
  AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryCall AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineLayout AguaLTrampolineStatusLayout AguaLTrampolineSuccessLayout AguaLTrampolineCaller
  AguaLTrampolineExit AguaLTrampolineErrorPaths AguaLTrampolineContinuations.
Set Implicit Arguments.
Module AguaLTrampolineExecute.
Local Opaque callState burned.
Theorem trampoline_execute prog (h:Host prog) G p entry start fd fuel m vs sp original target d :
  let count:=resultOf (resultsTable p) (nres (layoutTable G)) entry in
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  TrampolineSegments prog (layoutTable G) entry count (AguaL.nparams fd) start ->
  TrampolineInput G vs sp target original -> AguaL.nparams fd=entryArguments G ->
  DeclaredHeap (layoutTable G) m -> MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Entered G fd vs sp original target m d ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run p fuel entry vs m))
    (State d (addrOf h (burnSite (layoutTable G) (AguaL.nparams fd) start))).
Proof.
  intros count L WF Lookup Whole Segs Input Arity Domain Minimum Room Fuel Entry.
  pose proof (@status_layout prog h entry (callSite (layoutTable G) (AguaL.nparams fd) start) (segment_status Segs)) as Status.
  pose proof (@success_layout prog h (layoutTable G) entry count (successSite (layoutTable G) (AguaL.nparams fd) start) (segment_success Segs)) as Success.
  pose proof (segment_finish Segs) as Finish.
  assert (Table:U (regs (burned d) R15)=Z.of_nat (tableAddress G)).
  { rewrite burned_frame by discriminate; eapply entered_table_value; eassumption. }
  assert (Stack:U (regs (burned d) RSP)=Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate; eapply entered_stack_value; eassumption. }
  assert (Saved:CallerSaved G sp original target (burned d)).
  { apply burned_caller_saved; exact (entered_caller_saved Entry). }
  eapply burnFuel_correct; [exact (segment_burn Segs)|].
  destruct (Z.eqb (U (regs d R14)) 0) eqn:Zero.
  - eapply exhausted_run; [exact Arity|exact (input_stack_room Input)|exact Status|exact Finish|exact Saved].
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
      eapply trampoline_continuations; [exact L|exact WF|exact Lookup|exact Arity|exact Input|exact Status|exact Success|exact Finish| | |].
      * eapply caller_saved_call; [exact Input|exact Stack|exact Room|exact Saved].
      * rewrite call_register by discriminate; exact Table.
      * apply entry_call_top; assumption.
Qed.
Print Assumptions trampoline_execute.
End AguaLTrampolineExecute.
