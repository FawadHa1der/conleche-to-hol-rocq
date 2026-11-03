(** Actual global assignment: expression evaluation followed by the emitted
    table-cell store. Its ownership follows from instruction preservation,
    and expression errors jump to ca_error before the assignment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Ownership
  X64Frames X64ExitHoare X64StoreValues AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLHeapView
  AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly AguaLCompileContext AguaLCompileStmt AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Ownership
  X64Frames X64ExitHoare X64StoreValues AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLHeapView
  AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly AguaLCompileContext AguaLCompileStmt.
Set Implicit Arguments.
Module AguaLGlobalCommand.
Record GlobalResult c l d g e v t : Prop := {
  global_result_read : load 8 (dmem t) (descriptor t (tGlobal (tab c) g))=
    Some (U (AguaL.globals (AguaL.heap (AguaL.setHeap l (AguaL.setGlobal (AguaL.heap l) g v))) g));
  global_result_frame : Frame (union (footprint (exprContext c) d e 0) (region (descriptor d (tGlobal (tab c) g)) 8)) d t
}.
Theorem compile_gset_correct c w l d path g e v budget : AguaL.evalE e l=AguaL.Ok v ->
  Pre (exprContext c) w l d e 0 budget ->
  (exists old,load 8 (dmem d) (descriptor d (tGlobal (tab c) g))=Some old) ->
  Triple (compileS c path (AguaL.GSet g e)) (fun t=>t=d) (fun t=>GlobalResult c l d g e v t).
Proof.
  intros Eval P Owned; pose proof (@compileE_correct (exprContext c) w l e 0 budget d v Eval P) as Expr.
  pose proof (@triple_keeps _ _ _ d eq_refl Expr) as Kept.
  change (Triple (compileE (exprContext c) e 0++[movMR (slot R15 (tGlobal (tab c) g)) RAX])
    (fun t=>t=d) (fun t=>GlobalResult c l d g e v t)).
  eapply AguaLGenContract.AguaLGenContract.triple_bind; [exact Kept|]; intros mid [V Keep].
  eapply triple_weaken with (Q:=fun t=>t=storedValue 8 mid (slot R15 (tGlobal (tab c) g)) v);
    [intros t Eq; exact Eq| |eapply word_store_exact;
      [cbn [operandValue]; rewrite (value_rax V); reflexivity|]].
  - intros t Eq; subst t; constructor.
    + cbn [AguaL.setHeap AguaL.heap AguaL.setGlobal AguaL.globals]; rewrite Nat.eqb_refl.
      change (load 8 (store 8 (dmem mid) (descriptor mid (tGlobal (tab c) g)) (U v))
        (descriptor mid (tGlobal (tab c) g))=Some (U v)); apply load_store_word.
    + rewrite <-(descriptor_frame (tGlobal (tab c) g) (value_frame V)).
      eapply frame_trans; [exact (value_frame V)|apply frame_store].
  - change (exists old,load 8 (dmem mid) (descriptor mid (tGlobal (tab c) g))=Some old).
    rewrite (descriptor_frame _ (value_frame V)); eapply ownership_load; [exact Keep|exact Owned].
Qed.
Theorem compile_gset_error c w l d path g e err budget p run :
  AguaL.step p run (AguaL.GSet g e) l=AguaL.Error err -> Pre (exprContext c) w l d e 0 budget ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.GSet g e)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error P; cbn [AguaL.step] in Error; destruct (AguaL.evalE e l) as [v|ee] eqn:Eval; [discriminate|].
  inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact Eval|].
  apply exits_suffix; eapply compileE_error_correct; [exact Eval|exact P].
Qed.
Print Assumptions compile_gset_correct.
Print Assumptions compile_gset_error.
End AguaLGlobalCommand.
