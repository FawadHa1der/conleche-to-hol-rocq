(** Physical writable-cell separation is a persistent shared invariant:
    source updates preserve extents, while compiled stores preserve RSP/R15. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import AguaL AguaLBceFacts AguaLCompileContext AguaLHeapView AguaLLocalTarget AguaLTable AguaLTableByteUpdate
  AguaLTableWordUpdate AguaLTableSeparationSizes AguaLWFLeafSafe AguaLStableBases AguaLByteCommand AguaLWordCommand
  AguaLCompiledByteState AguaLCompiledWordState.
Import ListNotations AguaLBceFacts AguaLCompileContext AguaLHeapView AguaLLocalTarget AguaLTable AguaLTableByteUpdate
  AguaLTableWordUpdate AguaLTableSeparationSizes AguaLWFLeafSafe AguaLStableBases AguaLByteCommand AguaLWordCommand
  AguaLCompiledByteState AguaLCompiledWordState.
Set Implicit Arguments.
Module AguaLWriteSeparation.
Lemma byte_safe_stable ctx w l d u a A : StableBases d u -> ByteSafe ctx w l d a A -> ByteSafe ctx w l u a A.
Proof. intro Bases; unfold ByteSafe; rewrite !(stable_descriptor _ Bases); auto. Qed.
Lemma word_safe_stable ctx w l d u a A : StableBases d u -> WordSafe ctx w l d a A -> WordSafe ctx w l u a A.
Proof. intro Bases; unfold WordSafe; rewrite !(stable_descriptor _ Bases); auto. Qed.
Lemma locals_safe_stable c d u A : StableBases d u -> LocalsSafe c d A -> LocalsSafe c u A.
Proof. intros Bases Safe x X Alloc; unfold localSlot; rewrite (stable_local_address _ Bases); apply Safe; assumption. Qed.
Lemma byte_rest_stable c t w l d u a A : StableBases d u -> ByteRestSafe c t w l d a A -> ByteRestSafe c t w l u a A.
Proof.
  intros Bases Safe; constructor.
  - intros b Dom Other; eapply byte_safe_stable; [exact Bases|exact (byte_rest_bytes Safe Dom Other)].
  - intros b Dom; eapply word_safe_stable; [exact Bases|exact (byte_rest_words Safe b Dom)].
  - intros g G; rewrite (stable_descriptor _ Bases); exact (byte_rest_globals Safe G).
  - rewrite (stable_descriptor _ Bases); exact (byte_rest_rom Safe).
Qed.
Lemma word_rest_stable c t w l d u a A : StableBases d u -> WordRestSafe c t w l d a A -> WordRestSafe c t w l u a A.
Proof.
  intros Bases Safe; constructor.
  - intros b Dom; eapply byte_safe_stable; [exact Bases|exact (word_rest_bytes Safe b Dom)].
  - intros b Dom Other; eapply word_safe_stable; [exact Bases|exact (word_rest_words Safe Dom Other)].
  - intros g G; rewrite (stable_descriptor _ Bases); exact (word_rest_globals Safe G).
  - rewrite (stable_descriptor _ Bases); exact (word_rest_rom Safe).
Qed.
Theorem byte_write_safe_preserved c t w l l' d u a j : SameSizes l l' -> StableBases d u ->
  ByteWriteSafe c t w l d a j -> ByteWriteSafe c t w l' u a j.
Proof.
  intros Sizes Bases [Own [Rest Local]]; split; [unfold ByteSeparated; rewrite !(stable_descriptor _ Bases); exact Own|split].
  - eapply byte_rest_safe_sizes; [exact Sizes|eapply byte_rest_stable; eauto].
  - eapply locals_safe_stable; eauto.
Qed.
Theorem word_write_safe_preserved c t w l l' d u a j : SameSizes l l' -> StableBases d u ->
  WordWriteSafe c t w l d a j -> WordWriteSafe c t w l' u a j.
Proof.
  intros Sizes Bases [Own [Rest Local]]; split; [unfold WordSeparated; rewrite !(stable_descriptor _ Bases); exact Own|split].
  - eapply word_rest_safe_sizes; [exact Sizes|eapply word_rest_stable; eauto].
  - eapply locals_safe_stable; eauto.
Qed.
Definition WriteSeparation c t w l d :=
  (forall a,dom8 t a=true -> forall j,(X64Words.X64Words.U j<BinInt.Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)))%Z -> ByteWriteSafe c t w l d a j) /\
  (forall a,dom64 t (AguaL.tier0 a)=true -> forall j,(X64Words.X64Words.U j<BinInt.Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a))))%Z -> WordWriteSafe c t w l d a j).
Theorem write_separation_preserved c t w l l' d u : WriteSeparation c t w l d -> SameSizes l l' -> StableBases d u -> WriteSeparation c t w l' u.
Proof.
  intros [Bytes Words] Sizes Bases; split; intros a Dom j Bound.
  - eapply byte_write_safe_preserved; [exact Sizes|exact Bases|apply Bytes; [exact Dom|rewrite <- (proj1 Sizes a); exact Bound]].
  - eapply word_write_safe_preserved; [exact Sizes|exact Bases|apply Words; [exact Dom|rewrite <- (proj2 Sizes (AguaL.tier0 a)); exact Bound]].
Qed.
Theorem write_separation_context c t w l d fa : WriteSeparation c t w l d -> WriteSeparation (withFacts c fa) t w l d.
Proof.
  intros [Bytes Words]; split; intros a Dom j Bound.
  - destruct (Bytes a Dom j Bound) as [Own [Rest Local]]; split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
  - destruct (Words a Dom j Bound) as [Own [Rest Local]]; split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
Qed.
Print Assumptions write_separation_preserved.
End AguaLWriteSeparation.
