(** Actual CALL composition with the function source-fuel induction
    hypothesis. The final mutual proof supplies that hypothesis at smaller
    fuel; this lemma proves the physical caller/callee bridge itself. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLFramedState AguaLLocalState AguaLCallLocalRestoration AguaLStatementContract AguaLPhysicalReturn AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete AguaLFunctionSimulation AguaLFunctionTrees AguaLPhysicalLeafCallLocals.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLFramedState AguaLLocalState AguaLCallLocalRestoration AguaLStatementContract AguaLPhysicalReturn AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete AguaLFunctionSimulation AguaLFunctionTrees AguaLPhysicalLeafCallLocals.
Set Implicit Arguments.
Module AguaLPhysicalFunctionCall.
Local Opaque callState.
Theorem physical_function_call prog (h:Host prog) site entry G caller entryName f fd p fuel l d args vs F budget K :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  let next:=addrOf h (Datatypes.S site) in
  FunctionSimAt h G p entryName fuel -> AguaL.lookup p f=Some fd ->
  LayoutOk G -> FramedState G caller l d F budget -> allocation caller=nil -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  MinimumTable (layoutTable G) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d F -> CallRoom G d -> TmpFit (localsCount caller) F 0 budget ->
  List.length args=List.length vs -> List.length vs=AguaL.nparams fd ->
  (registerArguments args=false -> (List.length vs<=budget)%nat) -> CallValues caller args d vs ->
  UncheckedSpace G callee stacks f fd (callState d next) -> (U (regs d R14)<Z.of_nat fuel)%Z ->
  Segment prog site [Instruction (Call (functionLabel f))] ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  LocalCallConts G caller callee F d l (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))) h (Datatypes.S site) K ->
  Eventually (hostExecutable h) K (State d (addrOf h site)).
Proof.
  intros stacks callee next Functions Lookup L CallerState Alloc Domain Minimum R Bounds Room Fit ArgsCount Count Slots Values Unchecked Counter Site Body Conts.
  pose proof (framed_memory CallerState) as Memory.
  destruct (@physical_call_push G (AguaL.heap l) d F next L Memory Bounds Room) as [EnteredMemory EnteredBounds].
  pose proof (@physical_incoming_abi G caller fd args vs d F budget next L Bounds Fit Room ArgsCount Count Slots Values) as ABI.
  assert (Entry:labels (hostExecutable h) (functionLabel f)=addrOf h entry).
  { apply (@labelAt prog h entry (functionLabel f)); eapply segment_head; exact Body. }
  eapply call_continuation; [exact Site|eapply call_owned; [exact L|exact Memory|exact Bounds|exact Room]|].
  rewrite Entry; change (Eventually (hostExecutable h) K (State (callState d next) (addrOf h entry))).
  eapply (Functions f fd Lookup (AguaL.heap l) (callState d next) vs next EnteredMemory Domain Minimum).
  - rewrite call_register by discriminate; exact R.
  - exact EnteredBounds.
  - exact Count.
  - exact ABI.
  - exact Unchecked.
  - rewrite call_register by discriminate; exact Counter.
  - apply call_return_word.
  - exact Body.
  - constructor.
    + intros signal l' u Run Mem Returned Out; eapply local_call_success; [exact Conts|exact Run|exact Mem| | |exact Out].
      * eapply call_return_post; [exact Bounds|exact Room|exact Returned].
      * eapply call_caller_locals; [exact L|exact CallerState|exact Alloc|exact Room|exact Returned].
    + intros e u Run Plain Failed; eapply local_call_error; [exact Conts|exact Run|exact Plain|].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
    + intros value u Run Failed Value; eapply local_call_abort; [exact Conts|exact Run| |exact Value].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
    + intros u Failed; eapply local_call_exhausted; [exact Conts|].
      eapply call_error_post; [exact Bounds|exact Room|exact Failed].
Qed.
Print Assumptions physical_function_call.
End AguaLPhysicalFunctionCall.
