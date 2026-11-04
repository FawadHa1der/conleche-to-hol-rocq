(** Fixed-program composition: sibling callee segments stay in scope. *)
(** General if/else composition for all upstream continuations, including
    return, abort and tail return from the selected branch. *)
From Stdlib Require Import Strings.String Bool.Bool.
From ConLeche Require Import X64 X64Layout X64Hoare X64BranchHoare X64IfHoare X64IfContinuation X64JumpHoare AguaL AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLMemoryIf AguaLFramedState AguaLFramedCondition AguaLStatementPost
  AguaLPhysicalLayout AguaLControlFrame AguaLStatementContract AguaLStatementTail AguaLStatementAt.
Import X64 X64Layout X64Hoare X64BranchHoare X64IfHoare X64IfContinuation X64JumpHoare AguaLBce AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLMemoryIf AguaLFramedState AguaLFramedCondition AguaLStatementPost
  AguaLPhysicalLayout AguaLControlFrame AguaLStatementContract AguaLStatementTail AguaLStatementAt.
Set Implicit Arguments.
Module AguaLStatementIfAt.
Theorem statement_if_at prog (h:Host prog) G c path p fuel l d F budget condition a b : LayoutOk G -> FramedState G c l d F budget ->
  specialAbortIte c a b=false -> condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  (forall value u,FramedState G (branchContext c condition value) l u F budget -> SPost G F d u ->
    StatementRefinesAt h G (branchContext c condition value) (child path (if value then 4 else 5)) p fuel l u F budget (if value then a else b)) ->
  StatementRefinesAt h G c path p fuel l d F budget (AguaL.Ite condition a b).
Proof.
  intros L State General WF Bound Body k K Code Conts.
  pose proof (@framed_condition G c (child path 3) l d F budget condition false (label c path "E"%string) L State WF Bound) as Cond.
  destruct (AguaL.evalC condition l) as [value|err] eqn:E.
  - replace (Bool.eqb value false) with (negb value) in Cond by (destruct value; reflexivity).
    rewrite (@compile_ite_general c path condition a b General) in Code,Conts.
    unfold generalIte in Code,Conts; eapply if_continuation; [exact Code|exact Cond|reflexivity|].
    intros kb Selected End mid [Branch Post]; rewrite selected_code in Selected,End.
    eapply (Body value mid Branch Post); [exact Selected|]; constructor.
    + intros last out Run Frame Post'; apply End; eapply statement_normal; [exact Conts| | |eapply spost_trans; eauto].
      * rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
      * eapply control_frame_context with (c:=branchContext c condition value); [repeat split; reflexivity|exact Frame].
    + intros last out Run Frame Post'; eapply statement_break with (c:=c); [exact Conts| | |eapply spost_trans; eauto].
      * rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
      * eapply control_frame_context with (c:=branchContext c condition value); [repeat split; reflexivity|exact Frame].
    + intros vs last out Run Memory Post' Result; eapply statement_return with (c:=c); [exact Conts| |exact Memory|eapply spost_trans; eauto|exact Result].
      rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
    + intros err out Run Plain Post'; eapply statement_error; [exact Conts| |exact Plain|eapply spost_trans_g; eauto].
      rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
    + intros abortValue out Run Post' Value; eapply statement_abort; [exact Conts| |eapply spost_trans_g; eauto|exact Value].
      rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
    + intros out Post'; eapply statement_exhausted; [exact Conts|eapply spost_trans_g; eauto].
    + eapply statement_tail_forward; [exact Conts|reflexivity|reflexivity|reflexivity|exact Post|].
      intros vs last Run; rewrite (@step_ite_value p fuel condition a b l value E); exact Run.
  - destruct Cond as [Err Exit]; subst err; rewrite (@compile_ite_general c path condition a b General) in Code; unfold generalIte,ifCode in Code.
    eapply Exit; [eapply segment_app_left; exact Code|reflexivity|]; intros out Post.
    eapply statement_error; [exact Conts| |apply plain_bounds|exact Post]; cbn [AguaL.step]; rewrite E; reflexivity.
Qed.
Print Assumptions statement_if_at.
End AguaLStatementIfAt.
