(** Actual tail-frame release/JMP/RET composition with the function
    source-fuel induction hypothesis, retaining concrete protected posts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64RegFrame
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLTable AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalReturn AguaLPhysicalCallResultsPre
  AguaLCallAllowance AguaLPhysicalTailRelease AguaLPhysicalTailEntry AguaLTailIncomingABI AguaLTailResults AguaLProtectedReturnWord
  AguaLFunctionReturnContract AguaLNoCallFunctionComplete AguaLTailCallContract AguaLFunctionSimulation.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64RegFrame
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLTable AguaLInitialFlow AguaLDeclaredHeap
  AguaLCallArguments AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalReturn AguaLPhysicalCallResultsPre
  AguaLCallAllowance AguaLPhysicalTailRelease AguaLPhysicalTailEntry AguaLTailIncomingABI AguaLTailResults AguaLProtectedReturnWord
  AguaLFunctionReturnContract AguaLNoCallFunctionComplete AguaLTailCallContract AguaLFunctionSimulation.
Set Implicit Arguments.
Module AguaLPhysicalFunctionTail.
Theorem physical_function_tail prog (h:Host prog) k entry G caller entryName f fd p fuel l d args vs F budget K :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  FunctionSimAt h G p entryName fuel -> AguaL.lookup p f=Some fd -> LayoutOk G ->
  FramedState G caller l d F budget -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  registerArguments args=true -> List.length args=List.length vs -> List.length vs=AguaL.nparams fd -> CallValues caller args d vs ->
  CallAllowance G caller d -> (stackOf stacks f<=stackNeed caller)%nat -> (resultCount caller<=resultCount callee)%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z ->
  Segment prog k (releaseFrame F++[Instruction (Jump (functionLabel f))]) ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  TailCallConts G caller F d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))) h K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks callee Functions Lookup L Before Domain Minimum Register ArgsCount Count Values Allowance Need Results Counter Code Body Conts.
  destruct (@physical_return_word G (AguaL.heap l) d F (framed_memory Before) (framed_bounds Before)) as [target Return].
  assert (Entry:labels (hostExecutable h) (functionLabel f)=addrOf h entry).
  { apply (@labelAt prog h entry (functionLabel f)); eapply segment_head; exact Body. }
  eapply (@physical_tail_release G d F L (framed_bounds Before)); [eapply segment_app_left; exact Code|reflexivity|].
  intros start [Frame [Stack [Bounds Top]]].
  eapply ev_instruction; [eapply segment_instruction; eapply segment_app_right; exact Code|].
  cbn [interp All]; rewrite Entry.
  eapply (Functions f fd Lookup (AguaL.heap l) start vs target).
  - rewrite (rf_memory Frame); exact (framed_memory Before).
  - exact Domain.
  - exact Minimum.
  - rewrite (rf_regs Frame R15 ltac:(unfold oneReg; discriminate)); exact (framed_table Before).
  - exact Bounds.
  - exact Count.
  - eapply tail_incoming_abi; [exact Register|exact ArgsCount|exact Count|exact Values|exact Frame].
  - eapply tail_entry_unchecked; [exact L|exact (framed_bounds Before)|exact Allowance|exact Need|exact Stack].
  - rewrite (rf_regs Frame R14 ltac:(unfold oneReg; discriminate)); exact Counter.
  - rewrite (rf_memory Frame),Stack; exact Return.
  - exact Body.
  - constructor.
    + intros signal t u Run Memory Post Out.
      pose proof (@released_tail_post G F d start u Frame Top Post) as Returned.
      eapply tail_call_success; [exact Conts|exact Run|exact Memory|exact Returned| |].
      * eapply (@tail_result_out caller callee u (AguaL.retVal signal)); [exact (framed_projection Before)|exact Results|exact Out].
      * rewrite (@protected_return_pres G d u F L (framed_bounds Before) (tp_memory Returned)); exact Return.
    + intros err u Run Plain Post; eapply tail_call_error; [exact Conts|exact Run|exact Plain|].
      eapply released_error_post; [exact Frame|exact Top|exact Post].
    + intros value u Run Post Value; eapply tail_call_abort; [exact Conts|exact Run| |exact Value].
      eapply released_error_post; [exact Frame|exact Top|exact Post].
    + intros u Post; eapply tail_call_exhausted; [exact Conts|].
      eapply released_error_post; [exact Frame|exact Top|exact Post].
Qed.
Print Assumptions physical_function_tail.
End AguaLPhysicalFunctionTail.
