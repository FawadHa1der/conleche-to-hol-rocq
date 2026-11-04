(** Every exact retOk selector retains a temporary-only error frame. Direct
    evaluation follows its tail-first register order; fallback follows the
    source-list stack order. Both reach the real ca_error label. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64FullExit AguaL AguaLTemps AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLGenErrorContract AguaLArgsContract AguaLArgsErrorFrames AguaLReturnFallback AguaLDirectReturnContract AguaLReturnInitial
  AguaLActualReturn AguaLReturnWorkFrames AguaLDirectReturnErrorFrames.
Import ListNotations X64Words X64 X64FullExit AguaLTemps AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLGenErrorContract AguaLArgsContract AguaLArgsErrorFrames AguaLReturnFallback AguaLDirectReturnContract AguaLReturnInitial
  AguaLActualReturn AguaLReturnWorkFrames AguaLDirectReturnErrorFrames.
Set Implicit Arguments.
Module AguaLActualReturnErrorFrames.
Theorem compile_return_actual_error_frame c w l d path es err budget : AguaL.evalArgs es l=AguaL.Error err ->
  ActualReturnPre c w l d es budget -> Analysis (genContext c) l ->
  FullExits (compileS c path (AguaL.Return es)) "ca_error"%string (returnWork c) (directMemory c d budget) d.
Proof.
  intros Error P Analysis; unfold ActualReturnPre in P; destruct (retOk (allocation c) es (resultCount c)) eqn:Selected.
  - destruct es as [|first es]; [discriminate|]; cbn [compileS]; rewrite (@retDirect_nonempty c first es (resultCount c) Selected).
    apply full_exits_suffix; eapply directReturnCode_error_frame; [exact Selected|exact Error|exact P|exact Analysis].
  - rewrite (@return_fallback_factor c path es (@retDirect_none c es (resultCount c) Selected)); apply full_exits_suffix.
    unfold returnStackValues; apply full_exits_suffix; apply full_exits_memory; [intros q Q; right; left; exact Q|].
    eapply X64FrameExit.X64FrameExit.frame_exits_weaken; [|eapply compileArgs_error_frame; [exact Error|exact (proj1 P)]].
    unfold argsRegion,directMemory; rewrite Nat.sub_0_r; cbn [AguaLCompileExpr.AguaLCompileExpr.localCount exprContext]; apply temp_mono;
      [lia|exact (args_bound (proj1 P))].
Qed.
Print Assumptions compile_return_actual_error_frame.
End AguaLActualReturnErrorFrames.
