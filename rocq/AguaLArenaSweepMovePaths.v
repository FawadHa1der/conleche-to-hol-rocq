(** Moving to a free slot above the sweep preserves handled live paths and
    constructs the moved node's nonwrapping lookup path. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues
  AguaLArenaGrowthGeometry AguaLArenaGrowUpPath AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive
  AguaLArenaReinsertObservations AguaLArenaSweepInvariant.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaGrowthGeometry
  AguaLArenaGrowUpPath AguaLArenaReinsertPlaceModel AguaLArenaReinsertPreservesLive AguaLArenaReinsertObservations AguaLArenaSweepInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepMovePaths.
Theorem move_live_above a ob n bt cursor i j v q m : RawLayout a ob n m -> U i<U n -> U j<U n ->
  U i<U cursor -> U (upRead m a ob j)<=U bt -> forall k,U k<U n -> U cursor<=U k ->
  LiveU bt (upRead m a ob k) -> upRead (fst (reinsertPlacement a ob i j v q m)) a ob k=upRead m a ob k.
Proof.
  intros Layout I J Below Free k K Above [Live Small]; apply reinsert_value_other with n; try assumption.
  - intro Same; subst k; lia.
  - intro Same; subst k; lia.
Qed.
Theorem move_new_found a ob n bt hs cursor i j q m x distance : RawLayout a ob n m -> U i<U n -> U j<U n ->
  U i<U cursor -> U (upRead m a ob j)<=U bt -> U cursor<=U (home (hs x) n) ->
  U (home (hs x) n)+Z.of_nat distance<U n -> j=walk n (home (hs x) n) distance ->
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e))) ->
  FoundT a ob n bt hs i (fst (reinsertPlacement a ob i j (nodeWord bt x) q m)) x.
Proof.
  intros Layout I J Below Free Home Span At Path; split; [lia|]; exists distance; split; [exact Span|]; split.
  - rewrite <-At; apply reinsert_destination with n; assumption.
  - intros e E; rewrite move_live_above with (n:=n) (bt:=bt) (cursor:=cursor); try assumption.
    + exact (Path e E).
    + rewrite walk_nowrap by lia; lia.
    + rewrite walk_nowrap by lia; lia.
    + exact (Path e E).
Qed.
Print Assumptions move_new_found.
End AguaLArenaSweepMovePaths.
