(** Structural error correspondence for ordinary indexed reads. Nested index
    errors propagate; otherwise source bounds failure selects the actual exit. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Frames X64FrameExit
  AguaL AguaLCompileExpr AguaLCompilerRead AguaLHeapView AguaLRomRead AguaLBlockRead
  AguaLExprFacts AguaLExprContract AguaLFramedErrorContract AguaLReadFramedErrors AguaLBlockFramedErrors.
Import ListNotations X64Words X64 X64Frames X64FrameExit AguaLCompileExpr AguaLCompilerRead
  AguaLHeapView AguaLRomRead AguaLBlockRead AguaLExprFacts AguaLExprContract AguaLFramedErrorContract
  AguaLReadFramedErrors AguaLBlockFramedErrors.
Set Implicit Arguments.
Module AguaLExprReadFrames.
Theorem byte_expression_error_framed ctx w l a i : FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld8 a i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_framed; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; rewrite ldByte_checked; eapply byte_read_exits_framed.
  - eapply byteFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - reflexivity.
  - rewrite (value_rax V); exact E.
Qed.
Theorem word_expression_error_framed ctx w l a i : FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld64 a i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_framed; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; rewrite ldWord_checked; eapply word_read_exits_framed.
  - eapply wordFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - reflexivity.
  - rewrite (value_rax V); exact E.
Qed.
Theorem rom_expression_error_framed ctx w l xs i : FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ldc xs i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_framed; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; change (FrameExits (romReadCode ctx xs) "ca_error"%string (footprint ctx d (AguaL.Ldc xs i) k) t); eapply rom_read_exits_framed.
  - eapply romFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - rewrite (value_rax V); exact E.
Qed.
Theorem block_expression_error_framed ctx w l s i : FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld8x8 s i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_framed; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; change (FrameExits (byteBlockCode ctx s) "ca_error"%string (footprint ctx d (AguaL.Ld8x8 s i) k) t); eapply byte_block_exits_framed.
  - eapply sourceFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - rewrite (value_rax V); exact E.
Qed.
Print Assumptions block_expression_error_framed.
End AguaLExprReadFrames.
