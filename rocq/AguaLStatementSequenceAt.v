(** Fixed-program composition: sibling callee segments stay in scope. *)
(** Ordinary sequence composition for every upstream continuation,
    including return/abort and a tail return after earlier heap effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import X64 X64Layout X64Hoare AguaL AguaLBce AguaLCompileCond AguaLCompileContext AguaLCompileValues
  AguaLCompileStmt AguaLFlowState AguaLCompilerState AguaLFramedState AguaLStatementPost AguaLControlFrame AguaLStatementContract AguaLStatementTail AguaLStatementAt.
Import X64 X64Layout X64Hoare AguaLBce AguaLCompileCond AguaLCompileContext AguaLCompileValues
  AguaLCompileStmt AguaLFlowState AguaLCompilerState AguaLFramedState AguaLStatementPost AguaLControlFrame AguaLStatementContract AguaLStatementTail AguaLStatementAt.
Set Implicit Arguments.
Module AguaLStatementSequenceAt.
Theorem statement_sequence_at prog (h:Host prog) G c path p fuel l d F budget a b : tailCode c a b=None -> FramedState G c l d F budget ->
  StatementRefinesAt h G c (child path 1) p fuel l d F budget a ->
  (forall mid u,AguaL.step p (AguaL.exec p fuel) a l=AguaL.Ok (AguaL.Normal,mid) ->
    FramedState G (withFacts c (postF (boundsFacts c) a)) mid u F budget -> SPost G F d u ->
    StatementRefinesAt h G (withFacts c (postF (boundsFacts c) a)) (child path 2) p fuel mid u F budget b) ->
  StatementRefinesAt h G c path p fuel l d F budget (AguaL.Seq a b).
Proof.
  intros Tail Initial Left Right k K Code Conts.
  cbn [compileS] in Code,Conts; rewrite Tail in Code,Conts; rewrite List.length_app,Nat.add_assoc in Conts.
  pose proof (@segment_app_left prog k _ _ Code) as First; pose proof (@segment_app_right prog k _ _ Code) as Second.
  eapply Left; [exact First|]; constructor.
  - intros mid u Run State Post.
    assert (NextState:FramedState G (withFacts c (postF (boundsFacts c) a)) mid u F budget).
    { eapply control_frame_restore; [repeat split; reflexivity|exact State|].
      eapply flow_post; [exact (compiler_flow (framed_compiler Initial))|exact Run]. }
    eapply (Right mid u Run NextState Post); [exact Second|]; constructor.
    + intros last v Step State' Post'; eapply statement_normal; [exact Conts| | |eapply spost_trans; eauto].
      * cbn [AguaL.step]; rewrite Run; exact Step.
      * eapply control_frame_context with (c:=withFacts c (postF (boundsFacts c) a)); [repeat split; reflexivity|exact State'].
    + intros last v Step State' Post'; eapply statement_break with (c:=c); [exact Conts| | |eapply spost_trans; eauto].
      * cbn [AguaL.step]; rewrite Run; exact Step.
      * eapply control_frame_context with (c:=withFacts c (postF (boundsFacts c) a)); [repeat split; reflexivity|exact State'].
    + intros vs last v Step Memory Post' Result; eapply statement_return with (c:=c); [exact Conts| |exact Memory|eapply spost_trans; eauto|exact Result].
      cbn [AguaL.step]; rewrite Run; exact Step.
    + intros err v Step Plain Post'; eapply statement_error; [exact Conts| |exact Plain|eapply spost_trans_g; eauto].
      cbn [AguaL.step]; rewrite Run; exact Step.
    + intros value v Step Post' Value; eapply statement_abort; [exact Conts| |eapply spost_trans_g; eauto|exact Value].
      cbn [AguaL.step]; rewrite Run; exact Step.
    + intros v Post'; eapply statement_exhausted; [exact Conts|eapply spost_trans_g; eauto].
    + eapply statement_tail_forward; [exact Conts|reflexivity|reflexivity|reflexivity|exact Post|].
      intros vs last Step; cbn [AguaL.step]; rewrite Run; exact Step.
  - intros mid u Run State Post; eapply statement_break; [exact Conts| |exact State|exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros vs mid u Run Memory Post Result; eapply statement_return; [exact Conts| |exact Memory|exact Post|exact Result].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros err u Run Plain Post; eapply statement_error; [exact Conts| |exact Plain|exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros value u Run Post Value; eapply statement_abort; [exact Conts| |exact Post|exact Value].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - intros u Post; eapply statement_exhausted; [exact Conts|exact Post].
  - eapply statement_tail_forward; [exact Conts|reflexivity|reflexivity|reflexivity|apply spost_refl|].
    intros vs last Step; cbn [AguaL.step]; rewrite Step; reflexivity.
Qed.
Print Assumptions statement_sequence_at.
End AguaLStatementSequenceAt.
