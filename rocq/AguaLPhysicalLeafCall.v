(** Actual CALL to an independently proved call-free function, with no
    callee simulation assumption: pushed return word, both incoming ABIs,
    complete compiled callee, real RET, and every caller failure post. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLPhysicalLeafCall.
Local Opaque callState.
Theorem physical_leaf_call prog (h:Host prog) site entry G caller results stacks f fd p fuel m d args vs F budget K :
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd in
  let next:=addrOf h (Datatypes.S site) in
  stmtCalls (AguaL.body fd)=false -> functionWF p (layoutTable G) fd=true ->
  LayoutOk G -> MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d F -> CallRoom G d -> TmpFit (localsCount caller) F 0 budget ->
  List.length args=List.length vs -> List.length vs=AguaL.nparams fd ->
  (registerArguments args=false -> (List.length vs<=budget)%nat) -> CallValues caller args d vs ->
  UncheckedSpace G callee stacks f fd (callState d next) -> (U (regs d R14)<Z.of_nat fuel)%Z ->
  Segment prog site [Instruction (Call (functionLabel f))] ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd) ->
  FunctionConts G callee F d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h (Datatypes.S site) K ->
  Eventually (hostExecutable h) K (State d (addrOf h site)).
Proof.
  intros callee next Calls WF L Memory Domain Minimum R Bounds Room Fit ArgsCount Count Slots Values Unchecked Counter Site Body Conts.
  destruct (@physical_call_push G m d F next L Memory Bounds Room) as [EnteredMemory EnteredBounds].
  pose proof (@physical_incoming_abi G caller fd args vs d F budget next L Bounds Fit Room ArgsCount Count Slots Values) as ABI.
  assert (Entry:labels (hostExecutable h) (functionLabel f)=addrOf h entry).
  { apply (@labelAt prog h entry (functionLabel f)); eapply segment_head; exact Body. }
  eapply call_continuation; [exact Site|eapply call_owned; [exact L|exact Memory|exact Bounds|exact Room]|].
  rewrite Entry; change (Eventually (hostExecutable h) K (State (callState d next) (addrOf h entry))).
  eapply (@no_call_function_complete G results stacks f fd p fuel m (callState d next) vs next Calls WF L EnteredMemory Domain Minimum).
  - rewrite call_register by discriminate; exact R.
  - exact EnteredBounds.
  - exact Count.
  - exact ABI.
  - exact Unchecked.
  - rewrite call_register by discriminate; exact Counter.
  - apply call_return_word.
  - exact Body.
  - constructor.
    + intros signal l' u Run Mem Returned Out; eapply function_success; [exact Conts|exact Run|exact Mem| |exact Out].
      eapply call_return_post; [exact Bounds|exact Room|exact Returned].
    + intros e u Run Plain Failed; eapply function_error; [exact Conts|exact Run|exact Plain|].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
    + intros value u Run Failed Value; eapply function_abort; [exact Conts|exact Run| |exact Value].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
    + intros u Failed; eapply function_exhausted; [exact Conts|].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
Qed.
Print Assumptions physical_leaf_call.
End AguaLPhysicalLeafCall.
