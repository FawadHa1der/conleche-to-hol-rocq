(** Compose the actual prologue and complete initialization. The resulting
    local/cache state and owned temporary reserve are related to canonical
    source entry, for every source execution fuel and both success/errors.
    The compiled function body and call-result theorem remain subsequent
    obligations; they are not premises disguised as certificates here. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Ownership X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLAllocationFacts AguaLArithmetic AguaLActualTemps
  AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignEntry AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTrees
  AguaLCompileFunction AguaLFunctionPrologue AguaLFunctionEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLFunctionEntryRefinement
  AguaLMachineLocals AguaLStackOwnership AguaLFrameLocals AguaLStackCheckOwnership AguaLCalleeEntry.
Import ListNotations X64Words X64 X64Hoare X64Ownership X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLLocalTarget AguaLAllocationFacts AguaLArithmetic AguaLActualTemps AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignEntry
  AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTrees AguaLCompileFunction AguaLFunctionPrologue AguaLFunctionEntry
  AguaLFunctionLocals AguaLFullFunctionEntry AguaLFunctionEntryRefinement AguaLMachineLocals AguaLStackOwnership AguaLFrameLocals
  AguaLStackCheckOwnership AguaLCalleeEntry.
Set Implicit Arguments.
Module AguaLCalleePrefix.
Definition calleePrefix c stacks f fd := functionPrologue c stacks f fd++functionInitialization c fd.
Lemma initialization_stack_free c fd : AllocationGood c -> ~initializationRegisters c fd RSP.
Proof.
  intros Good [R|[R|[x [X R]]]]; try (unfold oneReg in R; discriminate).
  exact (@local_stack_free c x Good R).
Qed.
Theorem calleePrefix_refines c stacks f fd m d vs limit top : CalleeEntry c fd vs d ->
  StackOwned d limit top -> (U limit<=U (regs d RSP))%Z -> (U (regs d RSP)<=U top)%Z ->
  (requiredStack c stacks f fd<=U (regs d RSP)-U limit)%Z ->
  load 8 (dmem d) (addr d (AguaLCompilerLeaf.AguaLCompilerLeaf.slot R15 8))=Some (U limit) ->
  (forall x,In x (stmtRV (AguaL.body fd)) -> (x<AguaL.nlocals fd)%nat) ->
  Triple (calleePrefix c stacks f fd) (fun t=>t=d)
    (fun t=>exists mid,
      RegValue prologueRegisters d mid RSP (frameBase fd (regs d RSP)) /\
      FunctionEntryResult c fd (machineSource m c mid) mid vs t /\
      Reserves (regs t RSP) (localsCount c) (tempsS (allocation c) (resultCount c) (AguaL.body fd)) t /\
      forall p n, Related (Post (fun x=>In x (needZero (AguaL.nparams fd) (AguaL.body fd)))
        (seq 0 (AguaL.nparams fd)) (fst (stmtDA (AguaL.body fd) (Some (seq 0 (AguaL.nparams fd))) [])))
        (AguaL.exec p n (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs)))
        (AguaL.exec p n (AguaL.body fd) (entrySource fd (machineSource m c mid) vs))).
Proof.
  intros Entry Owned Lower Upper Room Limit Bound; unfold calleePrefix; eapply triple_bind;
    [eapply functionPrologue_stack with (m:=m) (limit:=limit) (top:=top);
      [exact (ce_nlocals Entry)|exact (ce_allocation Entry)|exact (ce_results Entry)|exact Owned|exact Lower|exact Upper|exact Room|exact Limit]|].
  intros mid [Frame [Locals Reserve]].
  assert (Initial: AguaLParameterEntry.AguaLParameterEntry.ParameterEntryPre c fd (machineSource m c mid) mid vs).
  { eapply callee_after_prologue; [exact Entry|exact Frame|exact Locals|].
    intro Framed; pose proof (@required_frame c stacks f fd Framed); pose proof (U_range limit); lia. }
  eapply triple_weaken; [intros t E; exact E| |eapply triple_keeps with (P:=fun t=>t=mid);
    [reflexivity|apply function_entry_refines; [exact Initial|exact Bound]]].
  intros t [[Finished Semantic] Keep]; exists mid; split; [exact Frame|split; [exact Finished|split]].
  - rewrite (full_regs (fe_frame Finished) RSP).
    + apply reserves_keeps with (d:=mid); [exact Reserve|exact Keep].
    + apply initialization_stack_free,function_allocation_good with (fd:=fd); [exact (ce_allocation Entry)|exact (ce_tier Entry)].
  - exact Semantic.
Qed.
Print Assumptions calleePrefix_refines.
End AguaLCalleePrefix.
