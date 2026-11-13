(** A real fresh nullary allocation is visible as the zero-level constructor. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaZeroCallConstruction.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows
  AguaLArenaLevelFreshView AguaLArenaZeroCallConstruction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroFreshDenotation.
Local Opaque U W.
Theorem zero_after_denotes N names graph m scratch :
  LevelConstructed graph -> LevelObserved graph m ->
  count (constructorSchema CZero) m (levelTierWord scratch)=W 0 ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (zeroAfter graph scratch)
    (makeHandle (constructorSchema CZero) (levelTierWord scratch) (W 0)) TreeZero.
Proof.
  intros Built Obs Empty Open.
  destruct (constructed_level_invariant graph Built) as [Size Rest].
  assert (Count:U (W 0)=Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) NodeZero)).
  { rewrite <-Empty; destruct Obs as [_ [P S]]; destruct scratch;
      [exact (zero_count _ _ _ S)|exact (zero_count _ _ _ P)]. }
  apply denotes_zero with (d:=W 0).
  exact (append_level_fresh graph scratch NodeZero (W 0)
    (decode (makeHandle (constructorSchema CZero) (levelTierWord scratch) (W 0))) (W 0)
    Size Count ltac:(reflexivity) Open).
Qed.
Print Assumptions zero_after_denotes.
End AguaLArenaZeroFreshDenotation.
