(** Actual trampoline CALL into the complete recursive compiler. All
    argument-placement and first-frame premises are derived from the
    original physical layout, including insufficient-stack execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64CallHoare X64CallContinuation
  AguaL AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLFunctionAllocation AguaLTable
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLCompiledFunctions AguaLInitialFlow AguaLDeclaredHeap AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush AguaLParameterSeparation
  AguaLFunctionReturnContract AguaLEntryFunction AguaLEntryCallPush AguaLEntryIncomingABI.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64CallHoare X64CallContinuation
  AguaLCompileContext AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLFunctionAllocation AguaLTable
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLCompiledFunctions AguaLInitialFlow AguaLDeclaredHeap AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush AguaLParameterSeparation
  AguaLFunctionReturnContract AguaLEntryFunction AguaLEntryCallPush AguaLEntryIncomingABI.
Set Implicit Arguments.
Module AguaLEntryCall.
Local Opaque callState.
Theorem entry_call_complete prog (h:Host prog) G p entry start fd fuel m d vs site K :
  let stacks:=stackTable entry p in
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks entry fd in
  let next:=addrOf h (Datatypes.S site) in
  LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) -> Segment prog site [Instruction (Call (functionLabel entry))] ->
  MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m -> MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  List.length vs=AguaL.nparams fd -> AguaL.nparams fd=entryArguments G -> EntryArgsReady G fd vs d ->
  (U (regs d R14)<Z.of_nat fuel)%Z ->
  FunctionExitConts G c 0 (callState d next) (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h next K ->
  Eventually (hostExecutable h) K (State d (addrOf h site)).
Proof.
  intros stacks c next L Program Lookup Whole Site Memory Domain Minimum Table SP Room Count Arity Args Counter Conts.
  assert (Functions:exists k,Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks entry fd)).
  { eapply compiled_function_lookup; [exact Lookup|unfold compileProgram,compileProgramTables in Whole; eapply segment_app_right,Whole]. }
  destruct Functions as [k Body].
  assert (Entry:labels (hostExecutable h) (functionLabel entry)=addrOf h k).
  { apply (@labelAt prog h k (functionLabel entry)); eapply segment_head,Body. }
  destruct (@entry_call_push G m d next L Memory SP Room) as [EnteredMemory EnteredBounds].
  eapply call_continuation; [exact Site|eapply entry_call_owned; eassumption|].
  rewrite Entry; change (Eventually (hostExecutable h) K (State (callState d next) (addrOf h k))).
  eapply (@entry_function_complete prog h G p entry start fd fuel m (callState d next) vs next Program Lookup Whole L
    EnteredMemory Domain Minimum).
  - rewrite call_register by discriminate; exact Table.
  - exact EnteredBounds.
  - exact Count.
  - intro CheckedRoom; change (requiredStack c stacks entry fd<=U (regs (callState d next) RSP)-Z.of_nat (stackLow G))%Z in CheckedRoom.
    eapply entry_incoming_abi; [exact L|exact Count|exact Arity|exact Args|exact SP|exact Room|].
    intro Many; pose proof (@program_function_wf p (layoutTable G) entry fd Program Lookup) as WF.
    pose proof (proj1 (@functionWF_parts p (layoutTable G) fd WF)) as Params.
    assert (Framed:frameless fd=false) by (apply stack_parameters_framed; assumption).
    pose proof (@required_frame c stacks entry fd Framed) as Need.
    rewrite call_stack,(@call_sp_unsigned G d (@entry_call_room G d SP Room)),SP in CheckedRoom; lia.
  - rewrite call_register by discriminate; exact Counter.
  - apply call_return_word.
  - exact Body.
  - exact Conts.
Qed.
Print Assumptions entry_call_complete.
End AguaLEntryCall.
