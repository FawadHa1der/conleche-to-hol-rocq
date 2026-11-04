(** General nested-loop compiler refinement by source fuel and structural
    command induction. Machine fuel is only bounded above by source fuel;
    real early exhaustion is always permitted, as in upstream StepSim and
    ExecSim. Every body/backedge premise is discharged by this induction. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTemps AguaLActualTemps AguaLBce AguaLCompileContext AguaLCompilerWF AguaLIfCommand
  AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler
  AguaLControlContract AguaLControlLeaves AguaLControlSequence AguaLControlIf AguaLControlWhile AguaLLoopStatements.
Import X64Words X64 AguaLTemps AguaLActualTemps AguaLBce AguaLCompileContext AguaLCompilerWF AguaLIfCommand
  AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler
  AguaLControlContract AguaLControlLeaves AguaLControlSequence AguaLControlIf AguaLControlWhile AguaLLoopStatements.
Set Implicit Arguments.
Module AguaLLoopCompiler.
Definition LoopExecSim fuel := forall s,LoopStatement s -> forall G c path p l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> ControlExecRefines G c path p fuel l d F budget s.
Theorem loop_step_refines fuel : LoopExecSim fuel -> forall s,LoopStatement s -> forall G c path p l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z -> ControlRefines G c path p fuel l d F budget s.
Proof.
  intros Exec s Loop; induction Loop; intros G c path p l d F budget L Domain State WF Bound Counter.
  - apply normal_control; eapply physical_data_refines; eauto.
  - apply break_control,State.
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound.
    eapply control_sequence; [apply loop_no_tail,Loop1|exact State| |].
    + eapply IHLoop1; [exact L|exact Domain|exact State|exact WA|lia|exact Counter].
    + intros mid u Run Frame Post; eapply IHLoop2; [exact L| |exact Frame|exact WB|cbn [withFacts allocation resultCount]; lia|].
      * eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
      * pose proof (sp_fuel Post); lia.
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound.
    eapply control_if; [exact L|exact State|apply loop_no_abort,Loop1|exact WC|lia|].
    intros [] u Frame Post; [eapply IHLoop1|eapply IHLoop2]; try exact L; try exact Domain; try exact Frame; try assumption;
      try (cbn [branchContext withFacts allocation resultCount]; lia); pose proof (sp_fuel Post); lia.
  - pose proof WF as WAll; cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WC WB]; cbn [tempsS] in Bound.
    eapply control_while; [exact L|exact State|exact WC|lia|exact Counter| |].
    + intros u Frame Post; eapply IHLoop; [exact L|exact Domain|exact Frame|exact WB|cbn [loopBodyContext withBreakFacts allocation resultCount]; lia|].
      pose proof (sp_fuel Post); lia.
    + intros mid u Run Frame Remaining; eapply Exec; [constructor; exact Loop|exact L| |exact Frame|exact WAll| |exact Remaining].
      * eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
      * cbn [tempsS loopHeadContext withFacts allocation resultCount]; exact Bound.
Qed.
Theorem loop_exec_refines fuel : LoopExecSim fuel.
Proof.
  induction fuel as [|fuel IH]; unfold LoopExecSim; intros s Loop G c path p l d F budget L Domain State WF Bound Counter.
  - pose proof (U_range (regs d R14)); cbn [Z.of_nat] in Counter; lia.
  - change (ControlRefines G c path p fuel l d F budget s).
    eapply loop_step_refines; [exact IH|exact Loop|exact L|exact Domain|exact State|exact WF|exact Bound|].
    rewrite Nat2Z.inj_succ in Counter; lia.
Qed.
Theorem physical_loop_step s : LoopStatement s -> forall G c path p fuel l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z -> ControlRefines G c path p fuel l d F budget s.
Proof. intros Loop G c path p fuel; apply loop_step_refines; [apply loop_exec_refines|exact Loop]. Qed.
Print Assumptions loop_exec_refines.
Print Assumptions physical_loop_step.
End AguaLLoopCompiler.
