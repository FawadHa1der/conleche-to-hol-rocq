(** Whole copy write regions are covered by the already separated word
    cells. This proves descriptor, other-object and local-stack preservation
    for arbitrary bounded copy lengths, with modular byte addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaL AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState
  AguaLTableWordUpdate AguaLWFLeafSafe AguaLTierWordCommand AguaLCompiledTierState AguaLWriteSeparation AguaLCopySharedGeometry.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState
  AguaLTableWordUpdate AguaLWFLeafSafe AguaLTierWordCommand AguaLCompiledTierState AguaLWriteSeparation AguaLCopySharedGeometry.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyRegions.
Definition arrayRegion w a first count := region (offset (wordBase w a) (8*first)) (8*count).
Lemma array_region_cell w a first count q : arrayRegion w a first count q ->
  exists j,(first<=j<first+count)%nat /\ region (offset (wordBase w a) (8*j)) 8 q.
Proof.
  intros [i [I Eq]]; exists (first+i/8)%nat; split.
  - pose proof (Nat.div_mod i 8 ltac:(lia)); pose proof (Nat.mod_upper_bound i 8 ltac:(lia)); lia.
  - exists (i mod 8)%nat; split; [apply Nat.mod_upper_bound; lia|].
    rewrite Eq,!offset_add; f_equal; pose proof (Nat.div_mod i 8 ltac:(lia)); lia.
Qed.
Record WordWriteRegion c t w l d a A : Prop := {
  write_region_length : wordSafe A (descriptor d (AguaLCompileExpr.AguaLCompileExpr.wordsLength (exprContext c) a));
  write_region_half : wordSafe A (descriptor d (AguaLCompileExpr.AguaLCompileExpr.halvesLength (exprContext c) a));
  write_region_base : wordSafe A (descriptor d (AguaLCompileExpr.AguaLCompileExpr.wordsBase (exprContext c) a));
  write_region_rest : WordRestSafe c t w l d a A;
  write_region_locals : LocalsSafe c d A
}.
Theorem word_write_region_cover c t w l d a B :
  (forall q,B q -> exists A,A q /\ WordWriteRegion c t w l d a A) -> WordWriteRegion c t w l d a B.
Proof.
  intro Cover; constructor.
  - intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (write_region_length Safe I Member).
  - intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (write_region_half Safe I Member).
  - intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (write_region_base Safe I Member).
  - constructor.
    + intros b Dom; split; [|split].
      * intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj1 (word_rest_bytes (write_region_rest Safe) b Dom) i I Member).
      * intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj1 (proj2 (word_rest_bytes (write_region_rest Safe) b Dom)) i I Member).
      * intros j J Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj2 (proj2 (word_rest_bytes (write_region_rest Safe) b Dom)) j J Member).
    + intros b Dom Other; split; [|split; [|split]].
      * intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj1 (word_rest_words (write_region_rest Safe) Dom Other) i I Member).
      * intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj1 (proj2 (word_rest_words (write_region_rest Safe) Dom Other)) i I Member).
      * intros i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj1 (proj2 (proj2 (word_rest_words (write_region_rest Safe) Dom Other))) i I Member).
      * intros j J i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (proj2 (proj2 (proj2 (word_rest_words (write_region_rest Safe) Dom Other))) j J i I Member).
    + intros g G i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (word_rest_globals (write_region_rest Safe) G I Member).
    + intros j J Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (word_rest_rom (write_region_rest Safe) J Member).
  - intros x X Alloc i I Q; destruct (Cover _ Q) as [A [Member Safe]]; exact (write_region_locals Safe X Alloc I Member).
Qed.
Theorem shared_copy_region c t w l d a first count : TableState c t w l d -> WriteSeparation c t w l d ->
  dom64 t a=true -> (first+count<=List.length (AguaL.words (AguaL.heap l) a))%nat ->
  WordWriteRegion c t w l d a (arrayRegion w a first count).
Proof.
  intros Table Separate Dom Bound; apply word_write_region_cover; intros q Q.
  destruct (@array_region_cell w a first count q Q) as [j [J Cell]].
  pose proof (@word_index_unsigned _ _ _ _ a j (table_words Table a Dom) ltac:(lia)) as Index.
  destruct (selected_tier a) as [n [value Eq]]; subst a.
  destruct (separated_tiers Separate n value Dom (W (Z.of_nat j)) ltac:(rewrite Index; lia)) as [[Len [Half Base]] [Rest Local]].
  exists (tierWordRegion w n value (W (Z.of_nat j))); split.
  - unfold tierWordRegion; rewrite Index; unfold offset in Cell; rewrite Nat2Z.inj_mul in Cell; exact Cell.
  - constructor; assumption.
Qed.
Print Assumptions shared_copy_region.
End AguaLCopyRegions.
