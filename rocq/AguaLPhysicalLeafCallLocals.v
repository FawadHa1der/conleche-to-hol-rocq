(** Actual leaf-call refinement with explicit restoration of caller locals.
    This strengthens the return continuation using the protected stack bytes
    of the actual callee frame, not a callee preservation assumption. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLFramedState AguaLLocalState AguaLCallLocalRestoration AguaLStatementContract AguaLPhysicalReturn AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare X64CallContinuation
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLStatementPost
  AguaLFramedState AguaLLocalState AguaLCallLocalRestoration AguaLStatementContract AguaLPhysicalReturn AguaLPhysicalCallPush AguaLPhysicalIncomingABI AguaLPhysicalCallPost AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLPhysicalLeafCallLocals.
Local Opaque callState.
Record LocalCallConts G caller callee F d l (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) kend K : Prop := {
  local_call_success : forall signal t u,R=AguaL.Ok (signal,t) -> MemRel G (AguaL.heap t) (dmem u) ->
    SPost G F d u -> LocalsAt caller (AguaL.State (AguaL.heap t) (AguaL.locals l)) u ->
    ResultOut callee (AguaL.retVal signal) u -> Eventually (hostExecutable h) K (State u (addrOf h kend));
  local_call_error : forall e u,R=AguaL.Error e -> PlainError e -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  local_call_abort : forall value u,R=AguaL.Error (AguaL.Aborted value) -> GPost G (frameTop d F) d u -> regs u RBX=value ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_abort"%string));
  local_call_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string))
}.
Theorem physical_leaf_call_locals prog (h:Host prog) site entry G caller results stacks f fd p fuel l d args vs F budget K :
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd in
  let next:=addrOf h (Datatypes.S site) in
  stmtCalls (AguaL.body fd)=false -> functionWF p (layoutTable G) fd=true ->
  LayoutOk G -> FramedState G caller l d F budget -> allocation caller=nil -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  MinimumTable (layoutTable G) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d F -> CallRoom G d -> TmpFit (localsCount caller) F 0 budget ->
  List.length args=List.length vs -> List.length vs=AguaL.nparams fd ->
  (registerArguments args=false -> (List.length vs<=budget)%nat) -> CallValues caller args d vs ->
  UncheckedSpace G callee stacks f fd (callState d next) -> (U (regs d R14)<Z.of_nat fuel)%Z ->
  Segment prog site [Instruction (Call (functionLabel f))] ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd) ->
  LocalCallConts G caller callee F d l (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))) h (Datatypes.S site) K ->
  Eventually (hostExecutable h) K (State d (addrOf h site)).
Proof.
  intros callee next Calls WF L CallerState Alloc Domain Minimum R Bounds Room Fit ArgsCount Count Slots Values Unchecked Counter Site Body Conts.
  pose proof (framed_memory CallerState) as Memory.
  destruct (@physical_call_push G (AguaL.heap l) d F next L Memory Bounds Room) as [EnteredMemory EnteredBounds].
  pose proof (@physical_incoming_abi G caller fd args vs d F budget next L Bounds Fit Room ArgsCount Count Slots Values) as ABI.
  assert (Entry:labels (hostExecutable h) (functionLabel f)=addrOf h entry).
  { apply (@labelAt prog h entry (functionLabel f)); eapply segment_head; exact Body. }
  eapply call_continuation; [exact Site|eapply call_owned; [exact L|exact Memory|exact Bounds|exact Room]|].
  rewrite Entry; change (Eventually (hostExecutable h) K (State (callState d next) (addrOf h entry))).
  eapply (@no_call_function_complete G results stacks f fd p fuel (AguaL.heap l) (callState d next) vs next Calls WF L EnteredMemory Domain Minimum).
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
Print Assumptions physical_leaf_call_locals.
End AguaLPhysicalLeafCallLocals.
