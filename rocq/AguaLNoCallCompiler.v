(** Complete source-fuel/structural refinement for every call-free statement,
    including all Return selectors, both specialized conditional aborts,
    ordinary abort, arbitrary nested loops and every protected continuation.
    This theorem assumes no command-body or recursive machine contract. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTemps AguaLActualTemps AguaLBce AguaLCompileContext AguaLCompilerWF AguaLIfCommand
  AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler
  AguaLControlLeaves AguaLStatementContract AguaLStatementLeaves AguaLStatementSequence AguaLStatementIf AguaLStatementWhile AguaLStatementIfAbort
  AguaLNoCallStatements AguaLAllocationUses AguaLFunctionAllocation AguaLTable.
Import X64Words X64 AguaLTemps AguaLActualTemps AguaLBce AguaLCompileContext AguaLCompilerWF AguaLIfCommand
  AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler
  AguaLControlLeaves AguaLStatementContract AguaLStatementLeaves AguaLStatementSequence AguaLStatementIf AguaLStatementWhile AguaLStatementIfAbort
  AguaLNoCallStatements AguaLAllocationUses AguaLFunctionAllocation AguaLTable.
Set Implicit Arguments.
Module AguaLNoCallCompiler.
Definition NoCallExecSim fuel := forall s,NoCallStatement s -> forall G c path p l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> StatementExecRefines G c path p fuel l d F budget s.
Theorem no_call_step_refines fuel : NoCallExecSim fuel -> forall s,NoCallStatement s -> forall G c path p l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z -> StatementRefines G c path p fuel l d F budget s.
Proof.
  intros Exec s NoCall; induction NoCall; intros G c path p l d F budget L Domain State WF Bound Arity Counter.
  - apply control_statement,normal_control; eapply physical_data_refines; eauto.
  - apply control_statement,break_control,State.
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; eapply return_statement; [exact L|exact State|exact (proj1 WF)|exact Arity|exact Bound].
  - eapply abort_statement; [exact L|exact State|exact WF|exact Bound].
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound; cbn [statementResults] in Arity.
    eapply statement_sequence; [apply no_call_no_tail,NoCall1|exact State| |].
    + eapply IHNoCall1; [exact L|exact Domain|exact State|exact WA|lia|lia|exact Counter].
    + intros mid u Run Frame Post; eapply IHNoCall2; [exact L| |exact Frame|exact WB|cbn [withFacts allocation resultCount]; lia|
        cbn [withFacts resultCount]; lia|].
      * eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
      * pose proof (sp_fuel Post); lia.
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound; cbn [statementResults] in Arity.
    destruct (specialAbortIte c a b) eqn:Special.
    + destruct (@special_abort_parts c a b Special) as [value [A [B Selected]]]; subst a b.
      destruct (eqb value (W 0)) eqn:Zero.
      * apply eqb_spec in Zero; subst value; eapply statement_if_zero; [exact L|exact State|exact WC|lia].
      * assert (Free:rbxFree c=true) by (destruct Selected; [congruence|assumption]).
        eapply statement_if_abort; [exact L|exact State|exact WC|lia|exact Zero|exact Free].
    + eapply statement_if; [exact L|exact State|exact Special|exact WC|lia|].
      intros [] u Frame Post; [eapply IHNoCall1|eapply IHNoCall2]; try exact L; try exact Domain; try exact Frame; try assumption;
        try (cbn [branchContext withFacts allocation resultCount]; lia); pose proof (sp_fuel Post); lia.
  - pose proof WF as WAll; cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WC WB]; cbn [tempsS] in Bound.
    eapply statement_while; [exact L|exact State|exact WC|lia|exact Counter| |].
    + intros u Frame Post; eapply IHNoCall; [exact L|exact Domain|exact Frame|exact WB|cbn [loopBodyContext withBreakFacts allocation resultCount]; lia|
        exact Arity|].
      pose proof (sp_fuel Post); lia.
    + intros mid u Run Frame Remaining; eapply Exec; [constructor; exact NoCall|exact L| |exact Frame|exact WAll| |exact Arity|exact Remaining].
      * eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
      * cbn [tempsS loopHeadContext withFacts allocation resultCount]; exact Bound.
Qed.
Theorem no_call_exec_refines fuel : NoCallExecSim fuel.
Proof.
  induction fuel as [|fuel IH]; unfold NoCallExecSim; intros s NoCall G c path p l d F budget L Domain State WF Bound Arity Counter.
  - pose proof (U_range (regs d R14)); cbn [Z.of_nat] in Counter; lia.
  - change (StatementRefines G c path p fuel l d F budget s).
    eapply no_call_step_refines; [exact IH|exact NoCall|exact L|exact Domain|exact State|exact WF|exact Bound|exact Arity|].
    rewrite Nat2Z.inj_succ in Counter; lia.
Qed.
Theorem physical_no_call_step s : stmtCalls s=false -> forall G c path p fuel l d F budget,
  LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z -> StatementRefines G c path p fuel l d F budget s.
Proof. intros NoCall G c path p fuel; apply no_call_step_refines; [apply no_call_exec_refines|apply no_call_complete,NoCall]. Qed.
Print Assumptions no_call_exec_refines.
Print Assumptions physical_no_call_step.
End AguaLNoCallCompiler.
