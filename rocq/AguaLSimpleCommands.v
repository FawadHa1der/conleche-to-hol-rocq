(** Skip, break, and abort use the actual emitted control flow. Literal zero
    aborts jump directly to ca_error; other aborts place their value in RBX
    and jump to ca_abort. Expression errors retain the ca_error path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame
  X64BranchHoare X64ExitHoare X64JumpHoare AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly AguaLCompileContext AguaLCompileStmt.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame
  X64BranchHoare X64ExitHoare X64JumpHoare AguaLCompilerLeaf AguaLCompileExpr
  AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly AguaLCompileContext AguaLCompileStmt.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLSimpleCommands.
Theorem compile_skip c path P : Triple (compileS c path AguaL.Skip) P P.
Proof. apply triple_nil. Qed.
Theorem compile_break c path P : BranchTriple (compileS c path AguaL.Break) (breakLabel c) true P P.
Proof. apply jump_branch. Qed.
Definition zeroStop e := match e with AguaL.Const k=>eqb k (W 0)|_=>false end.
Definition abortTarget e := if zeroStop e then "ca_error"%string else "ca_abort"%string.
Definition abortBody c e := compileE (exprContext c) e 0++[movRR RBX RAX;Instruction (Jump "ca_abort"%string)].
Lemma compile_abort_factor c path e : compileS c path (AguaL.Stop e)=
  if zeroStop e then [Instruction (Jump "ca_error"%string)] else abortBody c e.
Proof. destruct e; reflexivity. Qed.
Definition abortRegisters := regUnion scratch (oneReg RBX).
Theorem abort_body_correct c w l e d v budget : AguaL.evalE e l=AguaL.Ok v -> Pre (exprContext c) w l d e 0%nat budget ->
  BranchTriple (abortBody c e) "ca_abort"%string true (fun t=>t=d)
    (fun t=>FullFrame abortRegisters (footprint (exprContext c) d e 0) d t /\ regs t RBX=v).
Proof.
  intros Eval P; unfold abortBody; eapply triple_branch_bind;
    [exact (@compileE_correct (exprContext c) w l e 0%nat budget d v Eval P)|].
  intros mid V; change (BranchTriple ([movRR RBX RAX]++[Instruction (Jump "ca_abort"%string)]) "ca_abort"%string true
    (fun t=>t=mid) (fun t=>FullFrame abortRegisters (footprint (exprContext c) d e 0) d t /\ regs t RBX=v)).
  eapply triple_branch_bind with (Q:=fun t=>t=setReg mid RBX v).
  - eapply triple_weaken with (P:=fun t=>setReg t RBX (regs t RAX)=setReg mid RBX v) (Q:=fun t=>t=setReg mid RBX v);
      [intros t Eq; subst t; rewrite (value_rax V); reflexivity|intros t Eq; exact Eq|exact (@triple_movRR RBX RAX (fun t=>t=setReg mid RBX v))].
  - intros moved Eq; subst moved; eapply branch_weaken with (Q:=fun t=>t=setReg mid RBX v); [intros t Eq; exact Eq| |apply jump_branch].
    intros t Eq; subst t; split; [|cbn [regs setReg]; apply putReg_same].
    constructor; [|exact (frame_memory (value_frame V))|exact (frame_zmms (value_frame V))].
    intros r Not; cbn [regs setReg]; rewrite putReg_other.
    + apply (frame_regs (value_frame V)); intro R; apply Not; now left.
    + intro Eq; apply Not; right; exact Eq.
Qed.
Theorem compile_abort_correct c w l e d v budget path : AguaL.evalE e l=AguaL.Ok v -> Pre (exprContext c) w l d e 0%nat budget ->
  BranchTriple (compileS c path (AguaL.Stop e)) (abortTarget e) true (fun t=>t=d)
    (fun t=>FullFrame abortRegisters (footprint (exprContext c) d e 0) d t /\
      if zeroStop e then v=W 0 else regs t RBX=v).
Proof.
  intros Eval P; rewrite compile_abort_factor; unfold abortTarget; destruct (zeroStop e) eqn:Zero.
  - assert (Value : v=W 0).
    { destruct e; cbn [zeroStop] in Zero; try discriminate; cbn [AguaL.evalE] in Eval; inversion Eval; subst v.
      apply eqb_spec,Zero. }
    eapply branch_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply jump_branch].
    intros t Eq; subst t; split; [apply full_refl|exact Value].
  - eapply abort_body_correct; [exact Eval|exact P].
Qed.
Theorem compile_abort_error c w l e d err budget path : AguaL.evalE e l=AguaL.Error err -> Pre (exprContext c) w l d e 0%nat budget ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Stop e)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Eval P; split; [eapply evalE_error_is_bounds; exact Eval|].
  rewrite compile_abort_factor; destruct (zeroStop e) eqn:Zero.
  - destruct e; cbn [zeroStop] in Zero; try discriminate; discriminate Eval.
  - apply exits_suffix; eapply compileE_error_correct; [exact Eval|exact P].
Qed.
Print Assumptions compile_abort_correct.
Print Assumptions compile_abort_error.
End AguaLSimpleCommands.
