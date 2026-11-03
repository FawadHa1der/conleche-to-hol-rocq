(** Structural error correspondence for ordinary indexed reads. Nested index
    errors propagate; otherwise source bounds failure selects the actual exit. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Frames X64ExitHoare
  AguaL AguaLCompileExpr AguaLCompilerRead AguaLHeapView AguaLRomRead AguaLBlockRead
  AguaLExprFacts AguaLExprContract AguaLExprErrorContract AguaLReadErrors AguaLBlockErrors.
Import ListNotations X64Words X64 X64Frames X64ExitHoare AguaLCompileExpr AguaLCompilerRead
  AguaLHeapView AguaLRomRead AguaLBlockRead AguaLExprFacts AguaLExprContract AguaLExprErrorContract
  AguaLReadErrors AguaLBlockErrors.
Set Implicit Arguments.
Module AguaLExprReadErrors.
Theorem byte_expression_error ctx w l a i : ErrorCorrect ctx w l i -> ErrorCorrect ctx w l (AguaL.Ld8 a i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_exits; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; rewrite ldByte_checked; eapply byte_read_exits.
  - eapply byteFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - reflexivity.
  - rewrite (value_rax V); exact E.
Qed.
Theorem word_expression_error ctx w l a i : ErrorCorrect ctx w l i -> ErrorCorrect ctx w l (AguaL.Ld64 a i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_exits; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; rewrite ldWord_checked; eapply word_read_exits.
  - eapply wordFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - reflexivity.
  - rewrite (value_rax V); exact E.
Qed.
Theorem rom_expression_error ctx w l xs i : ErrorCorrect ctx w l i -> ErrorCorrect ctx w l (AguaL.Ldc xs i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_exits; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; change (Exits (romReadCode ctx xs) "ca_error"%string (fun u=>u=t)); eapply rom_read_exits.
  - eapply romFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - rewrite (value_rax V); exact E.
Qed.
Theorem block_expression_error ctx w l s i : ErrorCorrect ctx w l i -> ErrorCorrect ctx w l (AguaL.Ld8x8 s i).
Proof.
  intros IH k budget d err Eval P; destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_error_exits; [exact IH|exact Eval|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros j t V E; change (Exits (byteBlockCode ctx s) "ca_error"%string (fun u=>u=t)); eapply byte_block_exits.
  - eapply sourceFacts_frame; [exact A|exact Safe|exact (value_frame V)].
  - rewrite (value_rax V); exact E.
Qed.
Print Assumptions block_expression_error.
End AguaLExprReadErrors.
