(** Actual loop-head facts, body break label, and source-step restoration
    for arbitrary bodies. Code equality uses proved headF idempotence. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import AguaL AguaLBce AguaLBceKill AguaLCompileContext AguaLCompileStmt AguaLIfCommand AguaLWhileCommand
  AguaLCompilerState AguaLFlowState AguaLFramedState AguaLControlFrame.
Import AguaLBce AguaLBceKill AguaLCompileContext AguaLCompileStmt AguaLIfCommand AguaLWhileCommand
  AguaLCompilerState AguaLFlowState AguaLFramedState AguaLControlFrame.
Set Implicit Arguments.
Module AguaLControlLoopContext.
Lemma compile_while_head c path condition body : compileS (loopHeadContext c body) path (AguaL.While condition body)=
  compileS c path (AguaL.While condition body).
Proof. cbn [compileS loopHeadContext withFacts boundsFacts]; rewrite headF_idem; reflexivity. Qed.
Theorem framed_head G c l d F budget body : FramedState G c l d F budget -> FramedState G (loopHeadContext c body) l d F budget.
Proof.
  intro Frame; eapply framed_recontext with (c:=c); [repeat split; reflexivity|exact Frame|].
  apply flow_head; exact (compiler_flow (framed_compiler Frame)).
Qed.
Theorem framed_loop_body G c path l d F budget condition body :
  FramedState G (branchContext (loopHeadContext c body) condition true) l d F budget ->
  FramedState G (loopBodyContext c path condition body) l d F budget.
Proof.
  intro Frame; eapply framed_recontext with (c:=branchContext (loopHeadContext c body) condition true);
    [repeat split; reflexivity|exact Frame|exact (compiler_flow (framed_compiler Frame))].
Qed.
Theorem framed_loop_backedge G c path p fuel l l' d u F budget condition body signal :
  FramedState G (loopHeadContext c body) l d F budget ->
  ControlFrame G (loopBodyContext c path condition body) l' u F budget ->
  AguaL.step p (AguaL.exec p fuel) body l=AguaL.Ok (signal,l') -> FramedState G (loopHeadContext c body) l' u F budget.
Proof.
  intros Head Body Run; eapply control_frame_restore with (c:=loopBodyContext c path condition body);
    [repeat split; reflexivity|exact Body|].
  eapply flow_head_after; [exact (compiler_flow (framed_compiler Head))|exact Run].
Qed.
Print Assumptions compile_while_head.
Print Assumptions framed_loop_backedge.
End AguaLControlLoopContext.
