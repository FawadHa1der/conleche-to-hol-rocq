(** Lookup paths survive concrete reinsertion, and the newly placed node
    obtains the precise live path traversed by the actual wrapped probe. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant
  AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaGrowthGeometry
  AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertFound.
Theorem found_live_frame a ob n bt c hs m mf x : U bt+U c+1<halfModulus -> U x<U c -> 0<U n ->
  (forall j,U j<U n -> LiveU bt (upRead m a ob j) -> upRead mf a ob j=upRead m a ob j) ->
  FoundU a ob n bt hs m x -> FoundU a ob n bt hs mf x.
Proof.
  intros Bound X Positive Frame [d [At Path]]; exists d; split.
  - rewrite Frame; [exact At|apply walk_bounded,home_bounded; exact Positive|].
    rewrite At; apply node_word_live with c; assumption.
  - intros e E; rewrite Frame; [exact (Path e E)|apply walk_bounded,home_bounded; exact Positive|exact (Path e E)].
Qed.
Theorem reinsert_old_found a ob n bt c hs i j v q m x : RawLayout a ob n m -> U i<U n -> U j<U n ->
  U bt+U c+1<halfModulus -> U x<U c -> 0<U n -> halfModulus<=U (upRead m a ob i) ->
  (j=i \/ ~LiveU bt (upRead m a ob j)) -> FoundU a ob n bt hs m x ->
  FoundU a ob n bt hs (fst (reinsertPlacement a ob i j v q m)) x.
Proof.
  intros Layout I J Bound X Positive Marked Stop Found; eapply found_live_frame; try eassumption.
  intros k K Live; exact (proj1 (reinsert_live_preserved a ob n bt i j v q m Layout I J Marked Stop k K Live)).
Qed.
Theorem reinsert_new_found a ob n bt hs i j q m x distance : RawLayout a ob n m -> U i<U n -> U j<U n -> 0<U n ->
  halfModulus<=U (upRead m a ob i) -> (j=i \/ ~LiveU bt (upRead m a ob j)) ->
  j=walk n (home (hs x) n) distance ->
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e))) ->
  FoundU a ob n bt hs (fst (reinsertPlacement a ob i j (nodeWord bt x) q m)) x.
Proof.
  intros Layout I J Positive Marked Stop At Path; exists distance; split.
  - rewrite <-At; apply reinsert_destination with n; assumption.
  - intros e E.
    rewrite (proj1 (reinsert_live_preserved a ob n bt i j (nodeWord bt x) q m Layout I J Marked Stop
      (walk n (home (hs x) n) e) (walk_bounded n (home (hs x) n) e (home_bounded (hs x) n Positive)) (Path e E))).
    exact (Path e E).
Qed.
Print Assumptions reinsert_new_found.
End AguaLArenaReinsertFound.
