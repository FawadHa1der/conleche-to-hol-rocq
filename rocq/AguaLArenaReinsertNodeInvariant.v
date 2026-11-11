(** Every old node survives one actual reinsertion: the source becomes
    findable, a marked destination moves to source, and other paths/marks stay. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowthValues AguaLArenaGrowthNodeValues AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant
  AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations AguaLArenaReinsertFound.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaGrowthNodeValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive
  AguaLArenaReinsertObservations AguaLArenaReinsertFound.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertNodeInvariant.
Local Opaque U W add mul sub.
Theorem reinsert_nodes_preserved a ob n bt c hs i j q m x distance : RawLayout a ob n m ->
  U i<U n -> U j<U n -> 0<U n -> U bt+U c+1<halfModulus -> U x<U c ->
  upRead m a ob i=add (nodeWord bt x) markWord -> (j=i \/ ~LiveU bt (upRead m a ob j)) ->
  j=walk n (home (hs x) n) distance ->
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e))) ->
  (forall y,U y<U c -> (exists k,U k<U n /\ upRead m a ob k=add (nodeWord bt y) markWord) \/ FoundU a ob n bt hs m y) ->
  forall y,U y<U c ->
    (exists k,U k<U n /\ upRead (fst (reinsertPlacement a ob i j (nodeWord bt x) q m)) a ob k=add (nodeWord bt y) markWord) \/
    FoundU a ob n bt hs (fst (reinsertPlacement a ob i j (nodeWord bt x) q m)) y.
Proof.
  intros Layout I J Positive Bound X Source Stop At Path Nodes y Y.
  assert (Marked:halfModulus<=U (upRead m a ob i)) by (rewrite Source; apply node_word_marked with c; assumption).
  pose proof (reinsert_new_found a ob n bt hs i j q m x distance Layout I J Positive Marked Stop At Path) as NewFound.
  destruct (Nodes y Y) as [[k [K Old]]|Found].
  - destruct (eqb k i) eqn:AtSource.
    + apply eqb_spec in AtSource; subst k; right.
      assert (Same:y=x) by (apply marked_node_injective with bt c; try assumption; rewrite <-Old; exact Source).
      subst y; exact NewFound.
    + apply eqb_false in AtSource; destruct (eqb k j) eqn:AtTarget.
      * apply eqb_spec in AtTarget; subst k; left; exists i; split; [exact I|].
        rewrite (reinsert_values a ob n i j i (nodeWord bt x) q m Layout I J I),
          (proj2 (eqb_false j i) AtSource),eqb_refl.
        assert (TargetMarked:halfModulus<=U (upRead m a ob j)) by (rewrite Old; apply node_word_marked with c; assumption).
        rewrite (proj2 (Z.leb_le _ _) TargetMarked); exact Old.
      * apply eqb_false in AtTarget; left; exists k; split; [exact K|].
        rewrite reinsert_value_other with (n:=n) by assumption; exact Old.
  - right; apply reinsert_old_found with c; assumption.
Qed.
Print Assumptions reinsert_nodes_preserved.
End AguaLArenaReinsertNodeInvariant.
