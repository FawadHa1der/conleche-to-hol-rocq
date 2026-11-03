(** Structural refinement of exact compileArgs, for every expression form
    and every argument-list length. The result words are read from actual
    stack bytes, and previous argument slots survive each later evaluation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64Frames AguaL AguaLTemps AguaLCompileExpr AguaLGenContract
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill.
Import ListNotations X64Words X64 X64Memory X64Hoare X64Frames AguaLTemps AguaLCompileExpr AguaLGenContract
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill.
Set Implicit Arguments.
Module AguaLArgsCorrect.
Theorem compileArgs_correct c w l es : forall i budget d vs,
  AguaL.evalArgs es l=AguaL.Ok vs -> ArgsPre (exprContext c) w l d i es budget ->
  Triple (compileArgs c i es) (fun t=>t=d) (fun t=>ArgsResult (exprContext c) d i es vs t).
Proof.
  induction es as [|e es IH]; intros i budget d vs Eval P.
  - cbn [AguaL.evalArgs] in Eval; inversion Eval; subst vs; cbn [compileArgs].
    eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; constructor; [apply frame_refl|]. intros j v H; destruct j; discriminate.
  - cbn [AguaL.evalArgs] in Eval; destruct (AguaL.evalE e l) as [v|err] eqn:E; [|discriminate].
    cbn [AguaL.bind] in Eval; destruct (AguaL.evalArgs es l) as [values|err] eqn:Es; [|discriminate].
    cbn [AguaL.bind] in Eval; inversion Eval; subst vs; cbn [compileArgs]; rewrite app_assoc.
    eapply triple_bind with (Q:=fun t=>ArgsSpill (exprContext c) w l d i e es budget v t).
    + apply argument_spill_correct; [exact E|exact P].
    + intros ds Spill; eapply triple_weaken; [intros t Eq; exact Eq| |eapply IH; [reflexivity|exact (argument_tail Spill)]].
      intros t Rest; constructor.
      * eapply frame_weaken; [|eapply frame_trans; [exact (argument_frame Spill)|exact (args_frame Rest)]].
        intros q [Q|Q]; [exact Q|]. unfold argsRegion in Q; rewrite (frame_rsp (argument_frame Spill)) in Q.
        apply args_region_tail,Q.
      * intros j u J; destruct j as [|j].
        -- cbn [nth_error] in J; inversion J; subst u; replace (i+0)%nat with i by lia.
           eapply args_tail_saved; [|exact (args_bound (argument_tail Spill))|exact (args_fit P)|exact (args_frame Rest)|exact (argument_load Spill)].
           pose proof (args_bound P); cbn [tempsArgs] in H; lia.
        -- cbn [nth_error] in J; replace (i+Datatypes.S j)%nat with (i+1+j)%nat by lia.
           apply (args_values Rest),J.
Qed.
Print Assumptions compileArgs_correct.
End AguaLArgsCorrect.
