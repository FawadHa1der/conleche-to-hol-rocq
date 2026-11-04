(** Structural and source-fuel refinement of complete bodies whose callees
    are call-free. All constructs, nested loops and the actual optimized
    tail selector are covered in the concrete emitted program. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTemps AguaLActualTemps AguaLBce AguaLCompileCond AguaLCompileContext
  AguaLCompileValues AguaLCompileFunction AguaLCompilerWF AguaLIfCommand AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState
  AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler AguaLControlLeaves AguaLStatementLeaves AguaLStatementIfAbort
  AguaLLeafCallStatements AguaLAllocationUses AguaLFunctionAllocation AguaLFunctionTrees AguaLTable AguaLStatementAt AguaLStatementSequenceAt
  AguaLStatementIfAt AguaLStatementWhileCall AguaLCallerEnvironment AguaLPhysicalProgramLeafCall AguaLPhysicalProgramTail.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTemps AguaLActualTemps AguaLBce AguaLCompileCond AguaLCompileContext
  AguaLCompileValues AguaLCompileFunction AguaLCompilerWF AguaLIfCommand AguaLWhileCommand AguaLDeclaredHeap AguaLMemoryState
  AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalDataCompiler AguaLControlLeaves AguaLStatementLeaves AguaLStatementIfAbort
  AguaLLeafCallStatements AguaLAllocationUses AguaLFunctionAllocation AguaLFunctionTrees AguaLTable AguaLStatementAt AguaLStatementSequenceAt
  AguaLStatementIfAt AguaLStatementWhileCall AguaLCallerEnvironment AguaLPhysicalProgramLeafCall AguaLPhysicalProgramTail.
Set Implicit Arguments.
Module AguaLLeafCallCompiler.
Section Program.
Variable prog:list directive.
Variable h:Host prog.
Variables (G:physicalLayout) (p:list (String.string*AguaL.fundecl)) (stacks:ntree) (start:nat).
Hypothesis Layout:LayoutOk G.
Hypothesis WFProgram:programWF (layoutTable G) p=true.
Hypothesis Functions:Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p).
Definition LeafExecSim fuel := forall s,LeafCallStatement p s -> forall c path l d F budget,
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> CallerEnvironment G c p l d -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat -> (statementNeed stacks s<=stackNeed c)%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> StatementExecRefinesAt h G c path p fuel l d F budget s.
Theorem leaf_step_refines fuel : LeafExecSim fuel -> forall s,LeafCallStatement p s -> forall c path l d F budget,
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> CallerEnvironment G c p l d -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat -> (statementNeed stacks s<=stackNeed c)%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z -> StatementRefinesAt h G c path p fuel l d F budget s.
Proof.
  intros Exec s Fragment; induction Fragment; intros c path l d F budget Domain Environment Before WF Bound Arity Need Counter.
  - apply statement_refines_at,control_statement,normal_control; eapply physical_data_refines; eauto.
  - apply statement_refines_at,control_statement,break_control,Before.
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; apply statement_refines_at.
    eapply return_statement; [exact Layout|exact Before|exact (proj1 WF)|exact Arity|exact Bound].
  - apply statement_refines_at; eapply abort_statement; [exact Layout|exact Before|exact WF|exact Bound].
  - intros k K Code Conts; eapply physical_program_leaf_call; [exact Layout|exact WFProgram|exact Before|exact (caller_allocation Environment)|
      exact (caller_tier Environment)|exact WF|exact H|exact Domain|exact (caller_minimum Environment)|exact (caller_results Environment)|
      exact Bound|exact (caller_allowance Environment)|exact Need|exact Counter|exact Code|exact Functions|exact Conts].
  - destruct (tailCode c a b) as [tail|] eqn:Tail.
    + destruct (@tail_code_shape c a b tail Tail) as [xs [f [args [es [A B]]]]]; subst a b.
      intros k K Code Conts; eapply physical_program_tail; [exact Layout|exact WFProgram|exact Before|exact (caller_allocation Environment)|
        exact (caller_tier Environment)|exact WF|eapply leaf_call_targets; exact Fragment1|exact Domain|exact (caller_minimum Environment)|
        exact (caller_results Environment)|exact Bound|exact (caller_allowance Environment)|exact Need|exact Tail|exact Counter|
        exact Code|exact Functions|exact Conts].
    + cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound; cbn [statementResults] in Arity; cbn [statementNeed] in Need.
      eapply statement_sequence_at; [exact Tail|exact Before| |].
      * eapply IHFragment1; [exact Domain|exact Environment|exact Before|exact WA|lia|lia|lia|exact Counter].
      * intros mid u Run Next Post; eapply IHFragment2.
        -- eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
        -- eapply caller_environment_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact Environment|eapply step_same_sizes; exact Run|exact Post].
        -- exact Next.
        -- exact WB.
        -- cbn [withFacts allocation resultCount]; lia.
        -- cbn [withFacts resultCount]; lia.
        -- cbn [withFacts stackNeed]; lia.
        -- pose proof (sp_fuel Post); lia.
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound; cbn [statementResults] in Arity; cbn [statementNeed] in Need.
    destruct (specialAbortIte c a b) eqn:Special.
    + destruct (@special_abort_parts c a b Special) as [value [A [B Selected]]]; subst a b; apply statement_refines_at.
      destruct (eqb value (W 0)) eqn:Zero.
      * apply eqb_spec in Zero; subst value; eapply statement_if_zero; [exact Layout|exact Before|exact WC|lia].
      * assert (Free:rbxFree c=true) by (destruct Selected; [congruence|assumption]).
        eapply statement_if_abort; [exact Layout|exact Before|exact WC|lia|exact Zero|exact Free].
    + eapply statement_if_at; [exact Layout|exact Before|exact Special|exact WC|lia|].
      intros [] u Next Post; [eapply IHFragment1|eapply IHFragment2]; try exact Domain; try exact Next; try assumption;
        try (cbn [branchContext withFacts allocation resultCount stackNeed]; lia); try (pose proof (sp_fuel Post); lia).
      all: eapply caller_environment_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact Environment|repeat split; reflexivity|exact Post].
  - pose proof WF as WAll; cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WC WB]; cbn [tempsS] in Bound.
    eapply statement_while_call; [exact Layout|exact Before|exact WC|lia|exact Counter| |].
    + intros u Next Post; eapply IHFragment.
      * exact Domain.
      * eapply caller_environment_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact Environment|repeat split; reflexivity|exact Post].
      * exact Next.
      * exact WB.
      * cbn [loopBodyContext withBreakFacts allocation resultCount]; lia.
      * exact Arity.
      * exact Need.
      * pose proof (sp_fuel Post); lia.
    + intros mid u Run Next Post Remaining; eapply Exec.
      * apply LWhile,Fragment.
      * eapply declared_heap_sizes; [exact Domain|eapply step_same_sizes; exact Run].
      * eapply caller_environment_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact Environment|eapply step_same_sizes; exact Run|exact Post].
      * exact Next.
      * exact WAll.
      * cbn [tempsS loopHeadContext withFacts allocation resultCount]; exact Bound.
      * exact Arity.
      * exact Need.
      * exact Remaining.
Qed.
Theorem leaf_exec_refines fuel : LeafExecSim fuel.
Proof.
  induction fuel as [|fuel IH]; unfold LeafExecSim; intros s Fragment c path l d F budget Domain Environment Before WF Bound Arity Need Counter.
  - pose proof (U_range (regs d R14)); cbn [Z.of_nat] in Counter; lia.
  - change (StatementRefinesAt h G c path p fuel l d F budget s).
    eapply leaf_step_refines; [exact IH|exact Fragment|exact Domain|exact Environment|exact Before|exact WF|exact Bound|exact Arity|exact Need|].
    rewrite Nat2Z.inj_succ in Counter; lia.
Qed.
End Program.
Print Assumptions leaf_exec_refines.
End AguaLLeafCallCompiler.
