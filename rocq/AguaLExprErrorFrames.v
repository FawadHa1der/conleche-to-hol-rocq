(** All fifteen compileE forms now retain the concrete temporary and scratch
    frame at actual ca_error jumps, by structural proof of each emitted path. *)
From ConLeche Require Import AguaL AguaLTemps AguaLFramedErrorContract AguaLErrorFacts
  AguaLExprBinaryFrames AguaLExprReadFrames AguaLExprTierFrames.
Import AguaLTemps AguaLFramedErrorContract AguaLErrorFacts AguaLExprBinaryFrames
  AguaLExprReadFrames AguaLExprTierFrames.
Module AguaLExprErrorFrames.
Lemma leaf_error_framed ctx w l e : isSimple e=true -> FramedErrorCorrect ctx w l e.
Proof. intros Simple k budget d err E P; exfalso; eapply simple_no_error; eauto. Qed.
Theorem compileE_error_frame ctx w l e : FramedErrorCorrect ctx w l e.
Proof.
  induction e; try (apply leaf_error_framed; reflexivity);
    eauto using binary_expression_framed,compare_expression_framed,
      byte_expression_error_framed,word_expression_error_framed,rom_expression_error_framed,
      block_expression_error_framed,word_tier_expression_error_framed,
      half_tier_expression_error_framed,packed_tier_expression_error_framed,length_tier_expression_error_framed.
Qed.
Print Assumptions compileE_error_frame.
End AguaLExprErrorFrames.
