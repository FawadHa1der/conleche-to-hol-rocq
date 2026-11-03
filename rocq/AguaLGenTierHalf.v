(** Source-to-instruction correctness for generated fixed-half tiered reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr
  AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenNarrow AguaLGenTierPrefix AguaLGenTierWord.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr
  AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenNarrow AguaLGenTierPrefix AguaLGenTierWord.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTierHalf.
Theorem gen_tier_half_correct c w l a tier i high : TierLayout (core c) a ->
  Correct c w l tier -> Correct c w l i -> Correct c w l (AguaL.Ld32H a tier i high).
Proof.
  intros Layout IHT IHI dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE tier l) as [u|err] eqn:ET; [|discriminate].
  cbn [AguaL.bind] in E; destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.mapResult,AguaL.ld64,AguaL.checked in E.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (U j)) as [v|] eqn:Read; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [FT [FI Array]]; destruct (pre_registers P) as [ST SI].
  unfold SelectedFacts in Array; rewrite ET in Array.
  destruct Array as [Fit Len Half Base Data]. pose proof (@getZ_bound word _ _ _ Read) as Bound.
  assert (Length : 0<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<wordModulus)
    by (unfold wordModulus in *; lia).
  assert (Payload : load 4 (dmem d) (readAddress (ReadHalf high) (wordBase w (AguaL.tierA a u)) j)=Some (U (AguaL.half32b high v))).
  { eapply word_half_read; eauto. }
  cbn [gen] in G; destruct (isT (core c) tier) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_tier P)|exact Cached|exact ET]).
    assert (Free : ~allowed dst fr RSI) by (eapply cached_pool_free; [exact P|exact Cached]).
    eapply genLd32h_correct with (high:=high);
      [exact IHI|exact EI|exact P|exact FI|exact SI|apply tdesc_free; [exact (pre_table_reg P)|exact Free]|
       apply tdesc_free; [exact (pre_table_reg P)|exact Free]| |exact Length|exact (proj2 Bound)| |exact Payload|exact G].
    + rewrite (@tdesc_word_length (core c) a d RSI u Layout Mask); exact Len.
    + rewrite (@tdesc_word_base (core c) a d RSI u Layout Mask); exact Base.
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c tier temp rest) as [ct|] eqn:GT; [|discriminate].
    destruct (genLd32h (core c) (tdesc temp (wordsLength (core c) (AguaL.tier0 a)))
      (tdesc temp (wordsBase (core c) (AguaL.tier0 a))) high
      (checkTier c a tier i (minimumTier c a)) i (gen c i) dst rest) as [body|] eqn:Body; [|discriminate].
    cbn [obind option_map] in G; inversion G; subst code.
    eapply computed_tier_correct; [exact IHT|exact ET|exact GT|exact P|exact FT|exact ST|].
    intros dm Root Mask; pose proof (pre_drop_scratch P Root) as PM.
    destruct (pre_source PM) as [_ [FIM ArrayM]]; destruct (pre_registers PM) as [_ SIM].
    unfold SelectedFacts in ArrayM; rewrite ET in ArrayM.
    assert (Free : ~allowed dst rest temp) by (apply drop_pool_free; exact (pre_distinct P)).
    eapply genLd32h_correct with (high:=high);
      [exact IHI|exact EI|exact PM|exact FIM|exact SIM|apply tdesc_free; [exact (pre_table_reg PM)|exact Free]|
       apply tdesc_free; [exact (pre_table_reg PM)|exact Free]| |exact Length|exact (proj2 Bound)| | |exact Body].
    + rewrite (@tdesc_word_length (core c) a dm temp u Layout Mask); exact (wordLengthReads ArrayM).
    + rewrite (@tdesc_word_base (core c) a dm temp u Layout Mask); exact (wordBaseReads ArrayM).
    + rewrite (rf_memory Root); exact Payload.
Qed.
Print Assumptions gen_tier_half_correct.
End AguaLGenTierHalf.
