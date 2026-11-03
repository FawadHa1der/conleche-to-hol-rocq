(** Complete result correspondence for valInto/valRax, the value lowering
    used for arguments and return registers. Optimized and fallback paths
    share an explicit register/memory frame; errors reach ca_error. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLOperands AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect AguaLExprErrors
  AguaLExprBinary AguaLTierIndex AguaLErrorFacts AguaLBoundsOnly AguaLGen AguaLGenContract AguaLGenCorrect
  AguaLGenErrorContract AguaLGenErrors AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLGenPrimitive.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLOperands AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLTierIndex AguaLErrorFacts AguaLBoundsOnly
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLGenPrimitive.
Set Implicit Arguments.
Module AguaLValueRefinement.
Definition valueRegs r fr q := allowed r fr q \/ scratch q.
Definition valueMem c d e := AguaLExprContract.footprint (exprContext c) d e 0.
Record ValueResult c d e r fr t v : Prop := {
  result_frame : FullFrame (valueRegs r fr) (valueMem c d e) d t;
  result_value : regs t r=v
}.
Definition ValuePre c w l d e r fr budget := AguaLExprContract.Pre (exprContext c) w l d e 0 budget /\ IntoPre c w l d e r fr.
Lemma value_allowed r fr q : allowed r fr q -> valueRegs r fr q.
Proof. intros H; left; exact H. Qed.
Lemma value_one r fr q : oneReg r q -> valueRegs r fr q.
Proof. intros E; left; apply one_allowed,E. Qed.
Theorem valInto_correct c w l e r fr d v budget : AguaL.evalE e l=AguaL.Ok v -> ValuePre c w l d e r fr budget ->
  Triple (valInto c r fr e) (fun t=>t=d) (fun t=>ValueResult c d e r fr t v).
Proof.
  intros E [Expr Into]; unfold valInto; destruct (genInto c r fr e) as [code|] eqn:Gen.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply genInto_correct; [exact Gen|exact E|exact Into|exact (AguaLExprContract.pre_layouts Expr)]].
    intros t V; constructor; [apply full_from_register; eapply rf_weaken; [apply value_allowed|exact (rv_frame V)]|exact (rv_value V)].
  - destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load.
    + eapply triple_weaken; [intros t Eq; exact Eq| |eapply loadInto_reg_correct; [exact Load|]].
      * intros t V; constructor; [apply full_from_register; eapply rf_weaken; [apply value_one|exact (rv_frame V)]|exact (rv_value V)].
      * eapply facts_simple; [exact (AguaLExprContract.pre_facts Expr)|eapply loadInto_simple,Load|exact E].
    + eapply triple_bind; [exact (@AguaLExprCorrect.compileE_correct (exprContext c) w l e 0 budget d v E Expr)|].
      intros mid V; eapply triple_weaken with (P:=fun t=>setReg t r (regs t RAX)=setReg mid r (regs mid RAX))
        (Q:=fun t=>t=setReg mid r (regs mid RAX)).
      * intros t Eq; subst t; reflexivity.
      * intros last Eq; subst last; constructor.
        -- eapply full_trans_same; [apply full_from_memory; [intros q S; right; exact S|exact (value_frame V)]|].
           apply full_from_register; eapply rf_weaken; [apply value_one|apply rf_reg].
        -- cbn [regs setReg]; rewrite putReg_same; exact (value_rax V).
      * exact (@triple_movRR r RAX (fun t=>t=setReg mid r (regs mid RAX))).
Qed.
Theorem valInto_error c w l e r fr d err budget : AguaL.evalE e l=AguaL.Error err -> ValuePre c w l d e r fr budget ->
  Analysis (genContext c) l -> Exits (valInto c r fr e) "ca_error"%string (fun t=>t=d).
Proof.
  intros E [Expr Into] A; unfold valInto; destruct (genInto c r fr e) as [code|] eqn:Gen.
  - eapply genInto_error; [exact Gen|exact E|exact Into|exact (AguaLExprContract.pre_layouts Expr)|exact A].
  - destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load.
    + exfalso; eapply simple_no_error; [eapply loadInto_simple,Load|exact E].
    + apply exits_suffix; exact (@AguaLExprErrors.compileE_error_correct (exprContext c) w l e 0 budget d err E Expr).
Qed.
Theorem valInto_refines c w l e r fr d budget : ValuePre c w l d e r fr budget -> Analysis (genContext c) l ->
  match AguaL.evalE e l with
  | AguaL.Ok v=>Triple (valInto c r fr e) (fun t=>t=d) (fun t=>ValueResult c d e r fr t v)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (valInto c r fr e) "ca_error"%string (fun t=>t=d) end.
Proof.
  intros P A; destruct (AguaL.evalE e l) as [v|err] eqn:E.
  - eapply valInto_correct; eauto.
  - split; [eapply evalE_error_is_bounds,E|eapply valInto_error; eauto].
Qed.
Definition RaxPre c w l d e fr budget := AguaLExprContract.Pre (exprContext c) w l d e 0 budget /\
  AguaLGenContract.Pre (genContext c) w l d e RAX fr.
Theorem valRax_refines c w l e fr d budget : RaxPre c w l d e fr budget -> Analysis (genContext c) l ->
  match AguaL.evalE e l with
  | AguaL.Ok v=>Triple (valRax c fr e) (fun t=>t=d) (fun t=>ValueResult c d e RAX fr t v)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (valRax c fr e) "ca_error"%string (fun t=>t=d) end.
Proof.
  intros [Expr Gen] A; unfold valRax; destruct (gen (genContext c) e RAX fr) as [code|] eqn:Code;
    destruct (AguaL.evalE e l) as [v|err] eqn:E.
  - eapply triple_weaken; [intros t Eq; exact Eq| |exact (@gen_correct (genContext c) w l e (AguaLExprContract.pre_layouts Expr) RAX fr d v code Code E Gen)].
    intros t V; constructor; [apply full_from_register; eapply rf_weaken; [apply value_allowed|exact (rv_frame V)]|exact (rv_value V)].
  - split; [eapply evalE_error_is_bounds,E|].
    exact (@gen_error_correct (genContext c) w l e RAX fr d code err Code E Gen (AguaLExprContract.pre_layouts Expr) A).
  - eapply triple_weaken; [intros t Eq; exact Eq| |exact (@AguaLExprCorrect.compileE_correct (exprContext c) w l e 0 budget d v E Expr)].
    intros t V; constructor; [apply full_from_memory; [intros q S; right; exact S|exact (value_frame V)]|exact (value_rax V)].
  - split; [eapply evalE_error_is_bounds,E|exact (@AguaLExprErrors.compileE_error_correct (exprContext c) w l e 0 budget d err E Expr)].
Qed.
Print Assumptions valInto_refines.
Print Assumptions valRax_refines.
End AguaLValueRefinement.
