(** A freshly appended successor handle denotes the successor of the old
    child, by concrete row lookup and proved preservation of recursive views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccFreshDenotation.
Local Opaque U W.
Theorem succ_after_denotes N names graph m scratch key child :
  LevelConstructed graph -> LevelObserved graph m -> LevelDenotes N names graph key child ->
  U (count (constructorSchema CSucc) m (levelTierWord scratch))<nodeCapacity (constructorSchema CSucc) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (succAfter graph m scratch key)
    (makeHandle (constructorSchema CSucc) (levelTierWord scratch)
      (count (constructorSchema CSucc) m (levelTierWord scratch))) (TreeSucc child).
Proof.
  intros Built Obs Child Bound Open.
  destruct (constructed_level_invariant graph Built) as [Size Rest].
  assert (Count:U (count (constructorSchema CSucc) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (NodeSucc key))).
  { destruct Obs as [_ [P S]]; destruct scratch; [exact (succ_count _ _ _ S)|exact (succ_count _ _ _ P)]. }
  unfold succAfter.
  eapply denotes_succ with (u:=key) (d:=levelHasParam arenaTagTable m key).
  - exact (append_level_fresh graph scratch (NodeSucc key) (levelHasParam arenaTagTable m key)
      (decode (makeHandle (constructorSchema CSucc) (levelTierWord scratch)
        (count (constructorSchema CSucc) m (levelTierWord scratch))))
      (count (constructorSchema CSucc) m (levelTierWord scratch)) Size Count Bound Open).
  - eapply level_denotes_extend; [intros h a Same; exact Same| |exact Child].
    apply level_graph_views_extend; apply append_level_graph_extend; exact Size.
Qed.
Print Assumptions succ_after_denotes.
End AguaLArenaSuccFreshDenotation.
