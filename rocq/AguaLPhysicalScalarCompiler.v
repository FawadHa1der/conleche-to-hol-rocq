(** Structural physical refinement of every nested scalar command: all
    assignment/store selectors, sequences and general conditionals. The
    theorem has no assumed machine-body contract; each induction branch
    uses the exact emitted code and retains full protected error posts. *)
From Stdlib Require Import Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLDataStatements
  AguaLIfCommand AguaLPhysicalLayout AguaLFramedState AguaLPhysicalNormal AguaLPhysicalLeaves AguaLPhysicalSequence AguaLPhysicalIf.
Import AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLDataStatements
  AguaLIfCommand AguaLPhysicalLayout AguaLFramedState AguaLPhysicalNormal AguaLPhysicalLeaves AguaLPhysicalSequence AguaLPhysicalIf.
Set Implicit Arguments.
Module AguaLPhysicalScalarCompiler.
Inductive ScalarStatement : AguaL.stmt -> Prop :=
| SSkip : ScalarStatement AguaL.Skip
| SAssign x e : ScalarStatement (AguaL.Assign x e)
| SByte a i e : ScalarStatement (AguaL.St8 a i e)
| SWord a i e : ScalarStatement (AguaL.St64 a i e)
| STier a tier i e : ScalarStatement (AguaL.St64T a tier i e)
| SPacked a tier i e : ScalarStatement (AguaL.St32T a tier i e)
| SGlobal g e : ScalarStatement (AguaL.GSet g e)
| SSeq a b : ScalarStatement a -> ScalarStatement b -> ScalarStatement (AguaL.Seq a b)
| SIf condition a b : ScalarStatement a -> ScalarStatement b -> ScalarStatement (AguaL.Ite condition a b).
Lemma scalar_data s : ScalarStatement s -> DataStatement s.
Proof. intro Scalar; induction Scalar; constructor; assumption. Qed.
Theorem physical_scalar_refines s : ScalarStatement s -> forall G c path p fuel l d F budget,
  LayoutOk G -> FramedState G c l d F budget -> stmtWF p (localsCount c) (layoutTable G) s=true ->
  (tempsS (allocation c) (resultCount c) s<=budget)%nat -> PhysicalNormal G c path p fuel l d F budget s.
Proof.
  intro Scalar; induction Scalar; intros G c path p fuel l d F budget L State WF Bound.
  - apply physical_skip,State.
  - eapply physical_assign; eauto.
  - eapply physical_byte; eauto.
  - eapply physical_word; eauto.
  - eapply physical_tier; eauto.
  - eapply physical_packed; eauto.
  - eapply physical_global; eauto.
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound.
    eapply physical_sequence.
    + apply data_statement_no_tail,scalar_data,Scalar1.
    + apply data_statement_signal,scalar_data,Scalar2.
    + eapply IHScalar1; [exact L|exact State|exact WA|lia].
    + intros mid u Run Frame; eapply IHScalar2; [exact L|exact Frame|exact WB|cbn [allocation resultCount withFacts]; lia].
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound.
    eapply physical_if; [exact L|exact State|apply data_statement_no_abort,scalar_data,Scalar1|exact WC|lia| |].
    + intros []; apply data_statement_signal,scalar_data; assumption.
    + intros [] u Frame; [eapply IHScalar1|eapply IHScalar2]; try exact L; try exact Frame; try assumption;
        cbn [branchContext allocation resultCount withFacts]; lia.
Qed.
Print Assumptions physical_scalar_refines.
End AguaLPhysicalScalarCompiler.
