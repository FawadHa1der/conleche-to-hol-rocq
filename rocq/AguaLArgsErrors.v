(** Every failed source argument evaluation reaches the concrete ca_error
    label after precisely the preceding successful argument evaluations. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64ExitHoare AguaL AguaLCompileExpr AguaLExprErrors AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill AguaLArgsCorrect.
Import ListNotations X64 X64Hoare X64ExitHoare AguaLCompileExpr AguaLExprErrors AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill AguaLArgsCorrect.
Set Implicit Arguments.
Module AguaLArgsErrors.
Lemma evalArgs_error_is_bounds es l err : AguaL.evalArgs es l=AguaL.Error err -> err=AguaL.OutOfBounds.
Proof.
  induction es as [|e es IH]; cbn [AguaL.evalArgs]; [discriminate|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind].
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. intro H; inversion H; subst ee; apply IH; reflexivity.
  - intro H; inversion H; subst ee; eapply evalE_error_is_bounds; exact E.
Qed.
Theorem compileArgs_error c w l es : forall i budget d err,
  AguaL.evalArgs es l=AguaL.Error err -> ArgsPre (exprContext c) w l d i es budget ->
  Exits (compileArgs c i es) "ca_error"%string (fun t=>t=d).
Proof.
  induction es as [|e es IH]; intros i budget d err Error P; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error.
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    cbn [compileArgs]; rewrite app_assoc; eapply exits_prefix;
      [eapply argument_spill_correct; [exact E|exact P]|].
    intros ds Spill; eapply IH; [reflexivity|exact (argument_tail Spill)].
  - inversion Error; subst ee; cbn [compileArgs]; eapply exits_suffix;
      eapply compileE_error_correct; [exact E|exact (args_pre_head P)].
Qed.
Theorem compileArgs_refines c w l d i es budget : ArgsPre (exprContext c) w l d i es budget ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>Triple (compileArgs c i es) (fun t=>t=d) (fun t=>ArgsResult (exprContext c) d i es vs t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileArgs c i es) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intro P; destruct (AguaL.evalArgs es l) as [vs|err] eqn:E.
  - eapply compileArgs_correct; [exact E|exact P].
  - split; [eapply evalArgs_error_is_bounds; exact E|eapply compileArgs_error; [exact E|exact P]].
Qed.
Print Assumptions compileArgs_refines.
End AguaLArgsErrors.
