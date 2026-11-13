(** A freshly appended parameter handle denotes the parameter decoded from its stored name handle, by concrete row lookup and proved preservation of recursive views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaParamCallConstruction.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaParamCallConstruction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamFreshDenotation.
Local Opaque U W.
Theorem param_after_denotes N names graph m scratch key name :
  LevelConstructed graph -> LevelObserved graph m -> names key=Some name ->
  U (count (constructorSchema CParam) m (levelTierWord scratch))<nodeCapacity (constructorSchema CParam) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (paramAfter graph m scratch key)
    (makeHandle (constructorSchema CParam) (levelTierWord scratch)
      (count (constructorSchema CParam) m (levelTierWord scratch))) (TreeParam name).
Proof.
  intros Built Obs Name Bound Open.
  destruct (constructed_level_invariant graph Built) as [Size Rest].
  assert (Count:U (count (constructorSchema CParam) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (NodeParam key))).
  { destruct Obs as [_ [P S]]; destruct scratch; [exact (param_count _ _ _ S)|exact (param_count _ _ _ P)]. }
  unfold paramAfter.
  eapply denotes_param with (n:=key) (d:=W 1).
  - exact (append_level_fresh graph scratch (NodeParam key) (W 1)
      (decode (makeHandle (constructorSchema CParam) (levelTierWord scratch)
        (count (constructorSchema CParam) m (levelTierWord scratch))))
      (count (constructorSchema CParam) m (levelTierWord scratch)) Size Count Bound Open).
  - exact Name.
Qed.
Print Assumptions param_after_denotes.
End AguaLArenaParamFreshDenotation.
