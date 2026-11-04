(** Structural physical refinement of every DataStatement: all assignment
    and store selectors, scans, copies, sequences and general conditionals. The
    theorem has no assumed machine-body contract; each induction branch
    uses the exact emitted code and retains full protected error posts. *)
From Stdlib Require Import Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLDataStatements
  AguaLIfCommand AguaLPhysicalLayout AguaLFramedState AguaLPhysicalNormal AguaLPhysicalLeaves AguaLPhysicalSequence AguaLPhysicalIf AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalScanState AguaLPhysicalCopy64 AguaLPhysicalCopy8w.
Import AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLDataStatements
  AguaLIfCommand AguaLPhysicalLayout AguaLFramedState AguaLPhysicalNormal AguaLPhysicalLeaves AguaLPhysicalSequence AguaLPhysicalIf AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalScanState AguaLPhysicalCopy64 AguaLPhysicalCopy8w.
Set Implicit Arguments.
Module AguaLPhysicalDataCompiler.
Theorem physical_data_refines s : DataStatement s -> forall G c path p fuel l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget -> stmtWF p (localsCount c) (layoutTable G) s=true ->
  (tempsS (allocation c) (resultCount c) s<=budget)%nat -> PhysicalNormal G c path p fuel l d F budget s.
Proof.
  intro Data; induction Data; intros G c path p fuel l d F budget L Domain State WF Bound.
  - apply physical_skip,State.
  - eapply physical_assign; eauto.
  - eapply physical_byte; eauto.
  - eapply physical_word; eauto.
  - eapply physical_tier; eauto.
  - eapply physical_packed; eauto.
  - eapply physical_global; eauto.
  - eapply physical_scan; eauto.
  - eapply physical_copy64; [exact L|exact State|exact Domain|exact WF|exact Bound].
  - eapply physical_copy8w; [exact L|exact State|exact Domain|exact WF|exact Bound].
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound.
    eapply physical_sequence.
    + apply data_statement_no_tail,Data1.
    + apply data_statement_signal,Data2.
    + eapply IHData1; [exact L|exact Domain|exact State|exact WA|lia].
    + intros mid u Run Frame; eapply IHData2; [exact L| |exact Frame|exact WB|cbn [allocation resultCount withFacts]; lia].
      eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound.
    eapply physical_if; [exact L|exact State|apply data_statement_no_abort,Data1|exact WC|lia| |].
    + intros []; apply data_statement_signal; assumption.
    + intros [] u Frame; [eapply IHData1|eapply IHData2]; try exact L; try exact Domain; try exact Frame; try assumption;
        cbn [branchContext allocation resultCount withFacts]; lia.
Qed.
Print Assumptions physical_data_refines.
End AguaLPhysicalDataCompiler.
