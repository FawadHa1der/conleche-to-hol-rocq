(** Bounds failures in compileC's optimized and fallback comparison prefixes.
    The condition's final Boolean branch is never reached after an error. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 X64ExitHoare AguaL AguaLTemps AguaLErrorFacts AguaLCompileExpr AguaLScalar
  AguaLExprContract AguaLExprErrorContract AguaLExprBinaryErrors AguaLExprErrors
  AguaLGen AguaLGenErrorContract AguaLGenErrorCompose AguaLGenCompareErrors AguaLGenErrors
  AguaLCompileCond AguaLCondFallback AguaLCondCompare AguaLCondContract.
Import ListNotations X64 X64ExitHoare AguaLTemps AguaLErrorFacts AguaLCompileExpr AguaLScalar
  AguaLExprContract AguaLExprErrorContract AguaLExprBinaryErrors AguaLExprErrors
  AguaLGen AguaLGenErrorContract AguaLGenErrorCompose AguaLGenCompareErrors AguaLGenErrors
  AguaLCompileCond AguaLCondFallback AguaLCondCompare.
Set Implicit Arguments.
Module AguaLCondCompareErrors.
Theorem comparePrefix_error ctx w l op a b k budget d : (Fails a l \/ Fails b l) ->
  AguaLExprContract.Pre ctx w l d (AguaL.CmpW op a b) k budget ->
  Exits (comparePrefix ctx a b k) "ca_error"%string (fun t=>t=d).
Proof.
  intros Failure P; destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB];
    destruct (pre_layouts P) as [LA LB].
  unfold Fails in Failure; unfold comparePrefix; destruct (AguaL.evalE a l) as [va|errA] eqn:EA.
  - assert (BadB : exists err,AguaL.evalE b l=AguaL.Error err) by (destruct Failure as [[err H]|H]; [discriminate|exact H]).
    destruct BadB as [err EB]; destruct (cmpSimple ctx b) as [code|] eqn:B.
    + exfalso; eapply simple_no_error; [eapply cmpSimple_simple; exact B|exact EB].
    + eapply spill_right_error; [apply compileE_error_correct|exact EA|exact EB|exact P| |exact FA|exact FB|exact SA|exact SB|exact LA|exact LB].
      cbn [tempsE]; rewrite (@cmpSimple_complex ctx b B); reflexivity.
  - destruct (cmpSimple ctx b) as [code|] eqn:B.
    + eapply child_error_exits; [apply compileE_error_correct|exact EA|exact P| |exact FA|exact SA|exact LA].
      cbn [tempsE]; rewrite (@cmpSimple_simple ctx b code B); lia.
    + eapply child_error_exits; [apply compileE_error_correct|exact EA|exact P| |exact FA|exact SA|exact LA].
      cbn [tempsE]; rewrite (@cmpSimple_complex ctx b B); apply Nat.le_max_l.
Qed.
Theorem compile_compare_error c w l fn path op a b dst fr pol target k budget d err :
  AguaL.evalC (AguaL.Compare op a b) l=AguaL.Error err ->
  AguaLCondContract.Pre c w l d (AguaL.Compare op a b) dst fr k budget -> Analysis c l ->
  Exits (compileC c fn (dst::fr) path (AguaL.Compare op a b) pol target k) "ca_error"%string (fun t=>t=d).
Proof.
  intros E P Analysis; assert (Failure : Fails a l \/ Fails b l).
  { cbn [AguaL.evalC] in E; destruct (AguaL.evalE a l) as [va|errA] eqn:EA.
    - destruct (AguaL.evalE b l) as [vb|errB] eqn:EB; [discriminate|right; exists errB; exact EB].
    - left; exists errA; exact EA. }
  pose proof (AguaLCondContract.compare_expr_pre P) as EP.
  destruct (pre_layouts EP) as [LA LB]; rewrite compile_compare_code.
  destruct (genCmp (core c) op a b (gen c a) (gen c b) (dst::fr)) as [[cc prefix]|] eqn:G; apply exits_suffix.
  - eapply genCmp_error; [apply gen_error_correct|apply gen_error_correct|exact Failure|exact G|
      exact (AguaLCondContract.compare_gen_pre P)|exact LA|exact LB|exact Analysis].
  - eapply comparePrefix_error; [exact Failure|exact EP].
Qed.
Print Assumptions compile_compare_error.
End AguaLCondCompareErrors.
