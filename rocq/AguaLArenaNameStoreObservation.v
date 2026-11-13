(** The shared name graph observation follows from its three full physical
    store relations. String records include their actual pool contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryAppend AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaNameStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaNameStores.
Unset Implicit Arguments.
Module AguaLArenaNameStoreObservation.
Theorem name_stores_observed graph m :
  NullaryStore unit word NameKind (constructorSchema CAnon) m (nameScratchOpen graph)
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  NameStringStore m (nameScratchOpen graph)
    (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  NameNumberStore m (nameScratchOpen graph)
    (numRows (persistentNames graph)) (numRows (scratchNames graph)) -> NameObserved graph m.
Proof.
  intros [_ [Mode [AP [AS _]]]] [_ [_ [SP [SS _]]]] [_ [_ [NP [NS _]]]].
  split; [exact Mode|split].
  - constructor.
    + exact (proj1 AP).
    + exact (proj1 SP).
    + exact (proj1 NP).
    + intros i key At; exact (proj1 ((proj1 (proj2 (proj2 (proj2 SP)))) i key At)).
    + intros i key At; exact ((proj1 (proj2 (proj2 (proj2 NP)))) i key At).
  - constructor.
    + exact (proj1 AS).
    + exact (proj1 SS).
    + exact (proj1 NS).
    + intros i key At; exact (proj1 ((proj1 (proj2 (proj2 (proj2 SS)))) i key At)).
    + intros i key At; exact ((proj1 (proj2 (proj2 (proj2 NS)))) i key At).
Qed.
Theorem name_stores_join graph m :
  NullaryStore unit word NameKind (constructorSchema CAnon) m (nameScratchOpen graph)
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  NameStringStore m (nameScratchOpen graph)
    (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  NameNumberStore m (nameScratchOpen graph)
    (numRows (persistentNames graph)) (numRows (scratchNames graph)) -> NameStores graph m.
Proof.
  intros Anon Str Num; split; [apply name_stores_observed; assumption|].
  exact (conj Anon (conj Str Num)).
Qed.
Print Assumptions name_stores_join.
End AguaLArenaNameStoreObservation.
