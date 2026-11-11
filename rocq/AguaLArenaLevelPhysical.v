(** The physical/logical interface for level metadata consists only of the
    actual counters, scratch flag and three stored columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelNarrowObservation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelNarrowObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysical.
Record LevelTierObserved rows m t : Prop := {
  zero_count : U (readWord m (tier0 1) (add (W 8) t))=Z.of_nat (List.length (nodes (zeroRows rows)));
  succ_count : U (readWord m (tier0 1) (add (W 6) t))=Z.of_nat (List.length (nodes (succRows rows)));
  max_count : U (readWord m (tier0 1) (add (W 10) t))=Z.of_nat (List.length (nodes (maxRows rows)));
  imax_count : U (readWord m (tier0 1) (add (W 12) t))=Z.of_nat (List.length (nodes (imaxRows rows)));
  param_count : U (readWord m (tier0 1) (add (W 14) t))=Z.of_nat (List.length (nodes (paramRows rows)));
  succ_column : ColumnRelation word (handle LevelKind) word (W 0) 55 (fun d=>d) m t (succRows rows);
  max_column : ColumnRelation (word*word) (handle LevelKind) word (W 0) 56 (fun d=>d) m t (maxRows rows);
  imax_column : ColumnRelation (word*word) (handle LevelKind) word (W 0) 57 (fun d=>d) m t (imaxRows rows)
}.
Definition LevelObserved graph m :=
  negb (eqb (readWord m (tier0 1) (W 1)) (W 0))=levelScratchOpen graph /\
  LevelTierObserved (persistentLevels graph) m (W 0) /\
  LevelTierObserved (scratchLevels graph) m (W 1).
Local Opaque U W.
Lemma tier_word_cases t : U t<2 -> t=W 0 \/ t=W 1.
Proof.
  intros T; assert (Cases:U t=0 \/ U t=1) by (pose proof (U_range t); lia).
  destruct Cases as [E|E]; [left|right]; rewrite <-(W_U t),E; reflexivity.
Qed.
Theorem observed_level_tier graph m t : LevelObserved graph m -> U t<2 ->
  LevelTierObserved (levelRowsAt graph (U t)) m t.
Proof.
  intros [_ [P S]] T; destruct (tier_word_cases t T) as [E|E]; subst t; [exact P|exact S].
Qed.
Theorem observed_level_open graph m t : LevelObserved graph m ->
  ((U t =? 0) || levelScratchOpen graph)=true -> levelTierOpen m t=true.
Proof.
  intros [Flag _] Open; unfold levelTierOpen,eqb; rewrite <-Flag in Open.
  exact Open.
Qed.
Print Assumptions observed_level_tier.
End AguaLArenaLevelPhysical.
