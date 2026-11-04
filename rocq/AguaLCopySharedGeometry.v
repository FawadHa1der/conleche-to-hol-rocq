(** Copy-loop array separation and its saved temporary cell follow from
    the shared finite heap/layout invariant, including identical source
    and destination arrays. No per-copy separation certificate is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLTable AguaLTableState AguaLEvaluationState AguaLDeclaredHeap AguaLWordArrays AguaLCopySavedInvariant
  AguaLTierWordCommand AguaLCompiledTierState AguaLTableWordUpdate AguaLWriteSeparation.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLTable AguaLTableState AguaLEvaluationState AguaLDeclaredHeap AguaLWordArrays AguaLCopySavedInvariant
  AguaLTierWordCommand AguaLCompiledTierState AguaLTableWordUpdate AguaLWriteSeparation.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopySharedGeometry.
Lemma selected_tier a : exists n value,a=AguaL.tierA n value.
Proof. destruct a as [a []]; [exists a,(W 1)|exists a,(W 0)]; reflexivity. Qed.
Lemma word_index_unsigned ctx w l d a i : WordFacts ctx w l d a -> (i<List.length (AguaL.words (AguaL.heap l) a))%nat ->
  U (W (Z.of_nat i))=Z.of_nat i.
Proof. intros Facts Bound; rewrite U_W; apply Z.mod_small; pose proof (wordLengthFits Facts); lia. Qed.
Theorem shared_word_arrays_separated c t w l d : TableState c t w l d -> DeclaredHeap t (AguaL.heap l) -> WriteSeparation c t w l d ->
  WordArraysSeparated (wordBase w) (AguaL.heap l).
Proof.
  intros Table Domain Separate a b Other i j I J.
  pose proof (@nonempty_word_declared t (AguaL.heap l) a i Domain I) as DA.
  pose proof (@nonempty_word_declared t (AguaL.heap l) b j Domain J) as DB.
  pose proof (@word_index_unsigned _ _ _ _ a i (table_words Table a DA) I) as Index.
  destruct (selected_tier a) as [n [value Eq]]; subst a.
  destruct (separated_tiers Separate n value DA (W (Z.of_nat i)) ltac:(rewrite Index; lia)) as [_ [Rest _]].
  destruct (word_rest_words Rest DB ltac:(congruence)) as [_ [_ [_ Contents]]].
  intros x y X Y Eq; apply (Contents j J y Y).
  exists x; split; [exact X|]; unfold tierWordRegion.
  unfold offset in Eq; rewrite Index; rewrite Nat2Z.inj_mul in Eq; exact (eq_sym Eq).
Qed.
Theorem shared_word_arrays_away c t w l d budget : EvaluationState c t w l d budget -> DeclaredHeap t (AguaL.heap l) ->
  (1<=budget)%nat -> WordArraysAway (wordBase w) (AguaL.heap l) (addr d (tmp (exprContext c) 0)).
Proof.
  intros State Domain Budget a i I x y X Y Eq.
  pose proof (@nonempty_word_declared t (AguaL.heap l) a i Domain I) as Dom.
  destruct (safe_table_words (evaluation_separate State) a Dom) as [_ [_ [_ Contents]]].
  apply (Contents i I y Y); exists 0%nat; split; [lia|].
  exists x; split; [exact X|]; rewrite <-Eq; f_equal.
  apply tmpAddr_slot.
Qed.
Print Assumptions shared_word_arrays_separated.
Print Assumptions shared_word_arrays_away.
End AguaLCopySharedGeometry.
