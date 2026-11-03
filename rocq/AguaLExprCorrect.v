(** Structural correctness of the complete, pinned compileE definition.
    The induction covers all fifteen constructors, including every optimized
    binary/comparison path, all bounds-checked reads, cached tiers and spills.
    Its premises are finite memory/register observations and stack/table
    layout facts. There is no semantic refinement premise or assumed oracle.

    This is expression compilation correctness; command compilation, source
    checker lowering and the concrete checker artifact remain separate links. *)
From ConLeche Require Import AguaL AguaLExprInputs AguaLExprContract
  AguaLExprBinary AguaLExprReads AguaLExprTierReads AguaLExprTierLength.
Import AguaLExprInputs AguaLExprContract AguaLExprBinary AguaLExprReads
  AguaLExprTierReads AguaLExprTierLength.
Module AguaLExprCorrect.
Theorem compileE_correct ctx w l e : Correct ctx w l e.
Proof.
  induction e;
    try (apply scalar_correct; apply ScalarLeaf; reflexivity);
    eauto using binary_expression_correct,compare_expression_correct,
      byte_expression_correct,word_expression_correct,rom_expression_correct,
      block_expression_correct,word_tier_expression_correct,
      half_tier_expression_correct,packed_tier_expression_correct,
      length_tier_expression_correct.
Qed.
Print Assumptions compileE_correct.
End AguaLExprCorrect.
