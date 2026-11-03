(** Complete operand evaluation for the fallback command stores. The actual
    simple-value path and spill/reload path place the source index in RAX
    and source value in RDX, preserving the proved temporary interval. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare X64Frames X64ExitHoare X64CompilerBin
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompilerCompose AguaLLeafObservation AguaLTemps AguaLArithmetic
  AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLExprErrorContract AguaLExprBinary
  AguaLExprBinaryErrors AguaLErrorFacts AguaLTierIndex AguaLCompileContext AguaLCompileStmt AguaLSpillValues AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare X64Frames X64ExitHoare X64CompilerBin
  AguaLCompilerLeaf AguaLOperands AguaLCompilerCompose AguaLLeafObservation AguaLTemps AguaLArithmetic
  AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLExprErrorContract AguaLExprBinary
  AguaLExprBinaryErrors AguaLErrorFacts AguaLTierIndex AguaLCompileContext AguaLCompileStmt AguaLSpillValues.
Set Implicit Arguments.
Module AguaLEvalStore.
Definition pairExpr i e := AguaL.Binary BAdd i e.
Definition pairRegion c d i e := footprint (exprContext c) d (pairExpr i e) 0.
Definition PairPre c w l d i e budget := Pre (exprContext c) w l d (pairExpr i e) 0 budget.
Record PairResult c d i e j v t : Prop := {
  pair_frame : Frame (pairRegion c d i e) d t;
  pair_index : regs t RAX=j;
  pair_value : regs t RDX=v
}.
Theorem reloadStore_correct ctx k d j v : load 8 (dmem d) (addr d (tmp ctx k))=Some (U j) -> regs d RAX=v ->
  Triple [movRR RDX RAX;movRM RAX (tmp ctx k)] (fun t=>t=d)
    (fun t=>Frame emptyRegion d t /\ regs t RAX=j /\ regs t RDX=v).
Proof.
  intros Load Val p h pos t K Code Eq Next; subst t.
  eapply ev_movRR; [eapply segment_instruction; exact Code|].
  eapply ev_movRM; [eapply segment_instruction; exact (segment_tail Code)| |].
  - cbn [machine dmem setReg]; unfold tmp; rewrite (slot_rsp_frame _ (@frame_setReg emptyRegion d RDX (regs d RAX) ltac:(unfold scratch; auto))); exact Load.
  - rewrite W_U; replace (Datatypes.S (Datatypes.S pos)) with (pos+2)%nat by lia; apply Next; split.
    + eapply frame_empty_right; apply frame_setReg; unfold scratch; auto.
    + cbn [regs setReg]; rewrite !putReg_same,?putReg_other,?putReg_same by discriminate; auto.
Qed.
Theorem evalStore_correct c w l i e d j v budget : AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  PairPre c w l d i e budget -> Triple (evalStore c i e) (fun t=>t=d) (fun t=>PairResult c d i e j v t).
Proof.
  intros I E P; destruct (pre_facts P) as [FI FE]; destruct (pre_safe P) as [SI SE]; destruct (pre_layouts P) as [LI LE].
  unfold evalStore; destruct (loadInto (leafContext (exprContext c)) RDX e) as [code|] eqn:Load.
  - pose proof (@loadInto_simple (leafContext (exprContext c)) RDX e code Load) as Simple.
    assert (Temp : tempsE (pairExpr i e)=tempsE i) by (cbn [pairExpr tempsE]; rewrite Simple; reflexivity).
    assert (PI : Pre (exprContext c) w l d i 0 budget).
    { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact FI|exact SI|exact LI]. }
    pose proof (@compileE_correct (exprContext c) w l i 0 budget d j I PI) as CI.
    eapply AguaLGenContract.triple_bind; [exact CI|]; intros mid V.
    assert (F : Frame (pairRegion c d i e) d mid).
    { unfold pairRegion,footprint; rewrite Temp; exact (value_frame V). }
    assert (ReadyE : Ready (leafContext (exprContext c)) e mid v).
    { eapply facts_simple; [eapply facts_frame; [exact FE|exact SE|exact F]|exact Simple|exact E]. }
    eapply triple_weaken with (Q:=fun t=>t=setReg mid RDX v); [intros t Eq; exact Eq| |eapply loadInto_ready_correct; eauto].
    intros t Eq; subst t; constructor.
    + eapply frame_empty_right; [exact F|apply frame_setReg; unfold scratch; auto].
    + cbn [regs setReg]; rewrite putReg_other by discriminate; exact (value_rax V).
    + apply putReg_same.
  - pose proof (@loadInto_complex (leafContext (exprContext c)) RDX e Load) as Complex.
    assert (Temp : tempsE (pairExpr i e)=Nat.max (tempsE i) (1+tempsE e)) by (cbn [pairExpr tempsE]; rewrite Complex; reflexivity).
    rewrite app_assoc; eapply AguaLGenContract.triple_bind.
    + eapply spill_prefix_value; [exact I|exact P|exact Temp|exact FI|exact FE|exact SI|exact SE|exact LI|exact LE].
    + intros saved Spill; eapply AguaLGenContract.triple_bind; [exact (@compileE_correct (exprContext c) w l e 1 budget saved v E (spill_pre Spill))|].
      intros mid V; assert (Saved : load 8 (dmem mid) (addr mid (tmp (exprContext c) 0))=Some (U j)).
      { unfold tmp; rewrite (slot_rsp_frame _ (value_frame V)); rewrite (@frame_load _ saved mid _ 8 (value_frame V)).
        - exact (spill_load Spill).
        - rewrite tmpAddr_slot; unfold footprint; apply (@temp_spill_disjoint (regs saved RSP) (localCount (exprContext c)) 0 (tempsE e)).
          pose proof (pre_fit P); pose proof (pre_bound P); rewrite Temp in H0.
          pose proof (Nat.le_max_r (tempsE i) (1+tempsE e)); repeat rewrite Nat2Z.inj_add in *; lia. }
      eapply triple_weaken with (Q:=fun t=>Frame emptyRegion mid t /\ regs t RAX=j /\ regs t RDX=v);
        [intros t Eq; exact Eq| |eapply reloadStore_correct; [exact Saved|exact (value_rax V)]].
      intros out [Moves [AX DX]]; constructor; [|exact AX|exact DX].
      eapply frame_empty_right; [|exact Moves].
      eapply frame_weaken; [|eapply frame_trans; [exact (spill_frame Spill)|exact (value_frame V)]].
      unfold union; intros q [Root|Child]; [exact Root|].
      unfold pairRegion,footprint; rewrite Temp; unfold footprint in Child; rewrite (frame_rsp (spill_frame Spill)) in Child.
      eapply temp_mono; [lia| |exact Child]; pose proof (Nat.le_max_r (tempsE i) (1+tempsE e)); lia.
Qed.
Theorem evalStore_error c w l i e d err budget :
  AguaL.bind (AguaL.evalE i l) (fun j=>AguaL.bind (AguaL.evalE e l) (fun v=>AguaL.Ok (j,v)))=AguaL.Error err ->
  PairPre c w l d i e budget -> Exits (evalStore c i e) "ca_error"%string (fun t=>t=d).
Proof.
  intros Eval P; destruct (pre_facts P) as [FI FE]; destruct (pre_safe P) as [SI SE]; destruct (pre_layouts P) as [LI LE].
  unfold evalStore; destruct (AguaL.evalE i l) as [j|ei] eqn:I; destruct (loadInto (leafContext (exprContext c)) RDX e) as [code|] eqn:Load.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E; [discriminate|]; exfalso; eapply simple_no_error; [eapply loadInto_simple,Load|exact E].
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E; [discriminate|].
    eapply spill_right_error; [apply compileE_error_correct|exact I|exact E|exact P| |exact FI|exact FE|exact SI|exact SE|exact LI|exact LE].
    cbn [pairExpr tempsE]; rewrite (@loadInto_complex (leafContext (exprContext c)) RDX e Load); reflexivity.
  - eapply child_error_exits; [apply compileE_error_correct|exact I|exact P| |exact FI|exact SI|exact LI].
    cbn [pairExpr tempsE]; rewrite (@loadInto_simple (leafContext (exprContext c)) RDX e code Load); lia.
  - eapply child_error_exits; [apply compileE_error_correct|exact I|exact P| |exact FI|exact SI|exact LI].
    cbn [pairExpr tempsE]; rewrite (@loadInto_complex (leafContext (exprContext c)) RDX e Load); apply Nat.le_max_l.
Qed.
Print Assumptions evalStore_correct.
Print Assumptions evalStore_error.
End AguaLEvalStore.
