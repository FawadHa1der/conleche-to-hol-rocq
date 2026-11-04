(** Operand-evaluation failures retain their actual temporary-memory frame,
    including the successful index evaluation and spill before value failure. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FrameExit AguaL AguaLTemps AguaLOperands AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLCompileStmt AguaLExprContract AguaLExprFacts AguaLErrorFacts AguaLTierIndex AguaLFramedErrorContract
  AguaLExprBinaryFrames AguaLExprErrorFrames AguaLEvalStore.
Import X64Words X64 X64Frames X64FrameExit AguaLTemps AguaLOperands AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLCompileStmt AguaLExprContract AguaLExprFacts AguaLErrorFacts AguaLTierIndex AguaLFramedErrorContract
  AguaLExprBinaryFrames AguaLExprErrorFrames AguaLEvalStore.
Set Implicit Arguments.
Module AguaLEvalStoreFrames.
Theorem evalStore_error_frame c w l i e d err budget :
  AguaL.bind (AguaL.evalE i l) (fun j=>AguaL.bind (AguaL.evalE e l) (fun v=>AguaL.Ok (j,v)))=AguaL.Error err ->
  PairPre c w l d i e budget -> FrameExits (evalStore c i e) "ca_error"%string (pairRegion c d i e) d.
Proof.
  intros Eval P; destruct (pre_facts P) as [FI FE]; destruct (pre_safe P) as [SI SE]; destruct (pre_layouts P) as [LI LE].
  unfold evalStore; destruct (AguaL.evalE i l) as [j|ei] eqn:I; destruct (loadInto (leafContext (exprContext c)) RDX e) as [code|] eqn:Load.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E; [discriminate|]; exfalso; eapply simple_no_error; [eapply loadInto_simple,Load|exact E].
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E; [discriminate|].
    eapply spill_right_framed; [apply compileE_error_frame|exact I|exact E|exact P| |exact FI|exact FE|exact SI|exact SE|exact LI|exact LE].
    cbn [pairExpr tempsE]; rewrite (@loadInto_complex (leafContext (exprContext c)) RDX e Load); reflexivity.
  - eapply child_error_framed; [apply compileE_error_frame|exact I|exact P| |exact FI|exact SI|exact LI].
    cbn [pairExpr tempsE]; rewrite (@loadInto_simple (leafContext (exprContext c)) RDX e code Load); lia.
  - eapply child_error_framed; [apply compileE_error_frame|exact I|exact P| |exact FI|exact SI|exact LI].
    cbn [pairExpr tempsE]; rewrite (@loadInto_complex (leafContext (exprContext c)) RDX e Load); apply Nat.le_max_l.
Qed.
Print Assumptions evalStore_error_frame.
End AguaLEvalStoreFrames.
