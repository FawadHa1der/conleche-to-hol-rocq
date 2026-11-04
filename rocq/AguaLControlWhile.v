(** General protected While composition. The body may contain nested loops
    and breaks. A positive real counter invokes the smaller source exec
    contract; zero takes actual ca_exhausted regardless of source outcome. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64WhileHoare AguaL AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLWhileCommand AguaLCompilerFuel AguaLFuelCommand
  AguaLFramedState AguaLFramedCondition AguaLStatementPost AguaLPhysicalLayout AguaLControlFrame AguaLControlContract
  AguaLFramedFuel AguaLControlLoopContext.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64WhileHoare AguaLTemps AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLWhileCommand AguaLCompilerFuel AguaLFuelCommand
  AguaLFramedState AguaLFramedCondition AguaLStatementPost AguaLPhysicalLayout AguaLControlFrame AguaLControlContract
  AguaLFramedFuel AguaLControlLoopContext.
Set Implicit Arguments.
Module AguaLControlWhile.
Theorem control_while G c path p fuel l d F budget condition body : LayoutOk G -> FramedState G c l d F budget ->
  condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z ->
  (forall u,FramedState G (loopBodyContext c path condition body) l u F budget -> SPost G F d u ->
    ControlRefines G (loopBodyContext c path condition body) (child path 6) p fuel l u F budget body) ->
  (forall mid u,AguaL.step p (AguaL.exec p fuel) body l=AguaL.Ok (AguaL.Normal,mid) ->
    FramedState G (loopHeadContext c body) mid u F budget -> (U (regs u R14)<Z.of_nat fuel)%Z ->
    ControlExecRefines G (loopHeadContext c body) path p fuel mid u F budget (AguaL.While condition body)) ->
  ControlRefines G c path p fuel l d F budget (AguaL.While condition body).
Proof.
  intros L Initial WF Bound Counter Body Again prog h k K Code Conts.
  pose proof (@framed_head G c l d F budget body Initial) as Head.
  pose proof (@framed_condition G (loopHeadContext c body) (child path 3) l d F budget condition false
    (label c path "X"%string) L Head WF Bound) as Cond.
  rewrite compile_while_layout in Code.
  pose proof (@while_head_address prog h k _ _ _ _ _ Code) as HeadAddress.
  pose proof (@while_finish_address prog h k _ _ _ _ _ Code) as EndAddress.
  unfold whileCode in Code; cbn [app] in Code.
  pose proof (@segment_app_right prog (Datatypes.S k) (loopCondition c path condition body) _ (segment_tail Code)) as AfterCondition.
  pose proof (@segment_app_right prog (Datatypes.S k+List.length (loopCondition c path condition body))
    (loopBody c path condition body) _ AfterCondition) as AfterBody.
  pose proof (@segment_app_right prog (Datatypes.S k+List.length (loopCondition c path condition body)+List.length (loopBody c path condition body))
    AguaLCompileValues.AguaLCompileValues.burnFuel _ AfterBody) as Back.
  destruct (AguaL.evalC condition l) as [[]|err] eqn:Eval.
  - rewrite <-(@labelSizeZero prog h k (label c path "H"%string) (segment_head Code)).
    eapply Cond; [eapply segment_app_left; exact (segment_tail Code)|reflexivity|].
    intros entry [Branch Before]; eapply (Body entry (@framed_loop_body G c path l entry F budget condition body Branch) Before);
      [eapply segment_app_left; exact AfterCondition|]; constructor.
    + intros mid out Run Frame Post.
      assert (Combined:SPost G F d out) by (eapply spost_trans; [exact Before|exact Post]).
      assert (NextFrame:FramedState G (loopHeadContext c body) mid out F budget).
      { eapply framed_loop_backedge; [exact Head|exact Frame|exact Run]. }
      destruct (Z.eq_dec (U (regs out R14)) 0) as [Zero|Nonzero].
      * eapply (@burnFuel_zero_post G (frameTop out F) out Zero); [eapply segment_app_left; exact AfterBody|reflexivity|].
        intros exhausted GP; eapply control_exhausted; [exact Conts|eapply spost_trans_g; [exact Combined|exact GP]].
      * assert (Positive:(0<U (regs out R14))%Z) by (pose proof (U_range (regs out R14)); lia).
        eapply burnFuel_positive; [exact Positive|eapply segment_app_left; exact AfterBody|reflexivity|].
        intros burnedOut Eq; subst burnedOut; eapply ev_instruction; [eapply segment_instruction; exact Back|].
        cbn [interp All]; rewrite HeadAddress.
        assert (BurnPost:SPost G F d (burned out)) by (eapply spost_trans; [exact Combined|apply burned_spost,Positive]).
        assert (Remaining:(U (regs (burned out) R14)<Z.of_nat fuel)%Z).
        { rewrite burned_positive_value by exact Positive; pose proof (sp_fuel Combined); lia. }
        eapply (Again mid (burned out) Run (framed_burned NextFrame Positive) Remaining).
        -- rewrite compile_while_head,compile_while_layout; unfold whileCode; cbn [app]; exact Code.
        -- constructor.
           ++ intros last u Tail Result Last; rewrite compile_while_head; eapply control_normal; [exact Conts| | |eapply spost_trans; eauto].
              ** cbn [AguaL.step]; rewrite Eval,Run; exact Tail.
              ** eapply control_frame_context with (c:=loopHeadContext c body); [repeat split; reflexivity|exact Result].
           ++ intros last u Tail Result Last; eapply control_break with (c:=c); [exact Conts| | |eapply spost_trans; eauto].
              ** cbn [AguaL.step]; rewrite Eval,Run; exact Tail.
              ** eapply control_frame_context with (c:=loopHeadContext c body); [repeat split; reflexivity|exact Result].
           ++ intros u Tail Last; eapply control_error; [exact Conts| |eapply spost_trans_g; eauto].
              cbn [AguaL.step]; rewrite Eval,Run; exact Tail.
           ++ intros u Last; eapply control_exhausted; [exact Conts|eapply spost_trans_g; eauto].
    + intros mid out Run Frame Post; cbn [loopBodyContext breakLabel withBreakFacts].
      rewrite EndAddress; eapply control_normal; [exact Conts| | |eapply spost_trans; eauto].
      * cbn [AguaL.step]; rewrite Eval,Run; reflexivity.
      * eapply control_frame_context with (c:=loopBodyContext c path condition body); [repeat split; reflexivity|exact Frame].
    + intros out Run Post; eapply control_error; [exact Conts| |eapply spost_trans_g; eauto].
      cbn [AguaL.step]; rewrite Eval,Run; reflexivity.
    + intros out Post; eapply control_exhausted; [exact Conts|eapply spost_trans_g; eauto].
  - rewrite <-(@labelSizeZero prog h k (label c path "H"%string) (segment_head Code)).
    eapply Cond; [eapply segment_app_left; exact (segment_tail Code)|reflexivity|].
    intros out [State Post]; rewrite EndAddress; eapply control_normal; [exact Conts| | |exact Post].
    + cbn [AguaL.step]; rewrite Eval; reflexivity.
    + eapply control_frame_context with (c:=branchContext (loopHeadContext c body) condition false);
        [repeat split; reflexivity|apply framed_control_frame,State].
  - destruct Cond as [Error Exit]; subst err.
    rewrite <-(@labelSizeZero prog h k (label c path "H"%string) (segment_head Code)).
    eapply Exit; [eapply segment_app_left; exact (segment_tail Code)|reflexivity|].
    intros out Post; eapply control_error; [exact Conts| |exact Post]; cbn [AguaL.step]; rewrite Eval; reflexivity.
Qed.
Print Assumptions control_while.
End AguaLControlWhile.
