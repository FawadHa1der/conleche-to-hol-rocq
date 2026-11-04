(** Structural bounds-error refinement for the complete optimized generator.
    The analysis premise identifies its check selectors with the actual proved
    computation and source facts. The proof covers every Some-code result. *)
From ConLeche Require Import AguaL AguaLGenFramedErrorContract AguaLGenScalarErrorFrames
  AguaLGenArrayErrorFrames AguaLGenRomErrorFrames AguaLGenTierErrorFramePrefix AguaLGenTierWordErrorFrames
  AguaLGenTierHalfErrorFrames AguaLGenTierPackedErrorFrames.
Import AguaLGenFramedErrorContract AguaLGenScalarErrorFrames AguaLGenArrayErrorFrames AguaLGenRomErrorFrames
  AguaLGenTierErrorFramePrefix AguaLGenTierWordErrorFrames AguaLGenTierHalfErrorFrames AguaLGenTierPackedErrorFrames.
Module AguaLGenErrorFrames.
Theorem gen_error_correct c w l e : FramedErrorCorrect c w l e.
Proof.
  induction e; try (apply gen_leaf_error; reflexivity);
    eauto using gen_binary_error,gen_compare_error,gen_byte_error,gen_word_error,gen_rom_error,
      gen_tier_word_error,gen_tier_half_error,gen_packed_error,gen_tier_length_error.
  intros dst fr d code err G; discriminate.
Qed.
Print Assumptions gen_error_correct.
End AguaLGenErrorFrames.
