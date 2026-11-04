(** Exact ordinary sequence composition for arbitrary normal/break/error
    and early-exhaustion exits. Source equality restores forward facts for
    the second command; no local command or loop semantics is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLBce AguaLCompileCond AguaLCompileContext AguaLCompileValues
  AguaLCompileStmt AguaLFlowState AguaLCompilerState AguaLFramedState AguaLStatementPost AguaLControlFrame AguaLControlContract.
Import X64Words X64 X64Layout X64Hoare AguaLBce AguaLCompileCond AguaLCompileContext AguaLCompileValues
  AguaLCompileStmt AguaLFlowState AguaLCompilerState AguaLFramedState AguaLStatementPost AguaLControlFrame AguaLControlContract.
Set Implicit Arguments.
Module AguaLControlSequence.
Theorem control_sequence G c path p fuel l d F budget a b : tailCode c a b=None -> FramedState G c l d F budget ->
  ControlRefines G c (child path 1) p fuel l d F budget a ->
  (forall mid u,AguaL.step p (AguaL.exec p fuel) a l=AguaL.Ok (AguaL.Normal,mid) ->
    FramedState G (withFacts c (postF (boundsFacts c) a)) mid u F budget -> SPost G F d u ->
    ControlRefines G (withFacts c (postF (boundsFacts c) a)) (child path 2) p fuel mid u F budget b) ->
  ControlRefines G c path p fuel l d F budget (AguaL.Seq a b).
Proof.
  intros Tail Initial Left Right prog h k K Code Conts.
  cbn [compileS] in Code,Conts; rewrite Tail in Code,Conts; rewrite List.length_app,Nat.add_assoc in Conts.
  pose proof (@segment_app_left prog k _ _ Code) as First.
  pose proof (@segment_app_right prog k _ _ Code) as Second.
  eapply Left; [exact First|]; constructor.
  - intros mid u Run State Post.
    assert (NextState:FramedState G (withFacts c (postF (boundsFacts c) a)) mid u F budget).
    { eapply control_frame_restore; [repeat split; reflexivity|exact State|].
      eapply flow_post; [exact (compiler_flow (framed_compiler Initial))|exact Run]. }
    eapply (Right mid u Run NextState Post); [exact Second|]; constructor.
    + intros last v Step State' Post'; eapply control_normal; [exact Conts| | |eapply spost_trans; eauto].
      * cbn [AguaL.step]; rewrite Run; exact Step.
      * eapply control_frame_context with (c:=withFacts c (postF (boundsFacts c) a)); [repeat split; reflexivity|exact State'].
    + intros last v Step State' Post'; eapply control_break with (c:=c); [exact Conts| | |eapply spost_trans; eauto].
      * cbn [AguaL.step]; rewrite Run; exact Step.
      * eapply control_frame_context with (c:=withFacts c (postF (boundsFacts c) a)); [repeat split; reflexivity|exact State'].
    + intros v Step Post'; eapply control_error; [exact Conts| |eapply spost_trans_g; eauto].
      cbn [AguaL.step]; rewrite Run; exact Step.
    + intros v Post'; eapply control_exhausted; [exact Conts|eapply spost_trans_g; eauto].
  - intros mid u Run State Post; eapply control_break with (c:=c); [exact Conts| |exact State|exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros u Run Post; eapply control_error; [exact Conts| |exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros u Post; eapply control_exhausted; [exact Conts|exact Post].
Qed.
Print Assumptions control_sequence.
End AguaLControlSequence.
