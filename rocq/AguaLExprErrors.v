(** Complete error refinement for all fifteen compileE forms. Together with
    compileE_correct, this covers every result of source expression evaluation.
    No compiler bounds-elimination assumptions are needed by compileE. *)
From ConLeche Require Import AguaL AguaLTemps AguaLExprErrorContract AguaLErrorFacts
  AguaLExprBinaryErrors AguaLExprReadErrors AguaLExprTierErrors.
Import AguaLTemps AguaLExprErrorContract AguaLErrorFacts AguaLExprBinaryErrors
  AguaLExprReadErrors AguaLExprTierErrors.
Module AguaLExprErrors.
Lemma leaf_error ctx w l e : isSimple e=true -> ErrorCorrect ctx w l e.
Proof. intros Simple k budget d err E P; exfalso; eapply simple_no_error; eauto. Qed.
Theorem compileE_error_correct ctx w l e : ErrorCorrect ctx w l e.
Proof.
  induction e; try (apply leaf_error; reflexivity);
    eauto using binary_expression_error,compare_expression_error,
      byte_expression_error,word_expression_error,rom_expression_error,
      block_expression_error,word_tier_expression_error,
      half_tier_expression_error,packed_tier_expression_error,length_tier_expression_error.
Qed.
Print Assumptions compileE_error_correct.
End AguaLExprErrors.
