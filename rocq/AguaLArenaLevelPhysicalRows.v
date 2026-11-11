(** Count and column observations are projections of the already-proved
    store invariant, not semantic assumptions about a level interpretation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaColumns.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaColumns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysicalRows.
Local Opaque U W.
Lemma row_index_bound A (xs:list A) i x : nth_error xs (Z.to_nat (U i))=Some x ->
  U i<Z.of_nat (List.length xs).
Proof.
  intros Row; assert ((Z.to_nat (U i)<List.length xs)%nat).
  { apply nth_error_Some; rewrite Row; discriminate. }
  pose proof (U_range i); lia.
Qed.
Theorem tier_row_bounds A D k schema eq R hash key m t tb i x :
  TierRelation A D k schema eq R hash key m t tb ->
  nth_error (nodes tb) (Z.to_nat (U i))=Some x ->
  U i<U (count schema m t) /\ U i<nodeCapacity schema /\ R m t i x.
Proof.
  intros [Count [Capacity [_ [Records Rest]]]] Row.
  pose proof (row_index_bound A (nodes tb) i x Row).
  split; [rewrite Count; assumption|split; [lia|now apply Records]].
Qed.
Theorem column_row_read A I D fallback col f m t tb i x :
  ColumnRelation A I D fallback col f m t tb ->
  nth_error (nodes tb) (Z.to_nat (U i))=Some x ->
  readWord m (tierA col t) i=f (derivedAt A I D fallback tb (Z.to_nat (U i))).
Proof.
  intros [_ Column] Row; specialize (Column _ _ Row).
  rewrite Z2Nat.id,W_U in Column by exact (proj1 (U_range i)); exact Column.
Qed.
Print Assumptions tier_row_bounds.
Print Assumptions column_row_read.
End AguaLArenaLevelPhysicalRows.
