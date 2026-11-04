(** Actual argument-evaluation error paths retain the frame of all earlier
    argument spills. Partial stack writes are preserved rather than rolled back. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Frames X64FrameExit AguaL AguaLCompileExpr AguaLExprErrorFrames
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill.
Import ListNotations X64 X64Hoare X64Frames X64FrameExit AguaLCompileExpr AguaLExprErrorFrames
  AguaLCompileContext AguaLCompileValues AguaLArgsContract AguaLArgsSpill.
Set Implicit Arguments.
Module AguaLArgsErrorFrames.
Theorem compileArgs_error_frame c w l es : forall i budget d err,
  AguaL.evalArgs es l=AguaL.Error err -> ArgsPre (exprContext c) w l d i es budget ->
  FrameExits (compileArgs c i es) "ca_error"%string (argsRegion (exprContext c) d i es) d.
Proof.
  induction es as [|e es IH]; intros i budget d err Error P; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error.
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    cbn [compileArgs]; rewrite app_assoc; eapply frame_exits_prefix;
      [eapply argument_spill_correct; [exact E|exact P]|].
    intros ds Spill; split; [exact (argument_frame Spill)|].
    eapply frame_exits_weaken; [|eapply IH; [reflexivity|exact (argument_tail Spill)]].
    intros q Region; unfold argsRegion in Region; rewrite (frame_rsp (argument_frame Spill)) in Region.
    apply args_region_tail,Region.
  - inversion Error; subst ee; cbn [compileArgs]; apply frame_exits_suffix.
    eapply frame_exits_weaken; [apply args_region_head|eapply compileE_error_frame; [exact E|exact (args_pre_head P)]].
Qed.
Print Assumptions compileArgs_error_frame.
End AguaLArgsErrorFrames.
