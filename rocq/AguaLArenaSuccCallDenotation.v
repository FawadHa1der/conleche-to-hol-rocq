(** Complete successful source calls create a semantically correct successor
    and restore the caller. Scratch visibility follows the actual store flag. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction
  AguaLArenaSuccCallConstruction AguaLArenaSuccFreshDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction
  AguaLArenaSuccCallConstruction AguaLArenaSuccFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccCallDenotation.
Local Opaque U W.
Theorem succ_call_denotes_persistent N names graph p name fuel state key child j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) false
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  exists i, values=[i] /\ locals final=locals state /\
    LevelConstructed (succAfter graph (heap state) false key) /\
    LevelObserved (succAfter graph (heap state) false key) (heap final) /\
    LevelDenotes N names (succAfter graph (heap state) false key)
      (makeHandle (constructorSchema CSucc) (W 0) i) (TreeSucc child).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  destruct (succ_call_constructs_persistent graph p name fuel state key j d values final Built Obs
    (level_denotes_view N names graph key child Child) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed Observed]]]].
  exists (count (constructorSchema CSucc) (heap state) (W 0)); split; [exact Values|];
    split; [exact Locals|]; split; [exact Constructed|]; split; [exact Observed|].
  exact (succ_after_denotes N names graph (heap state) false key child Built Obs Child Bound ltac:(discriminate)).
Qed.
Theorem succ_call_denotes_scratch N names graph p name fuel state key child j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) true
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  exists i, values=[i] /\ locals final=locals state /\
    LevelConstructed (succAfter graph (heap state) true key) /\
    LevelObserved (succAfter graph (heap state) true key) (heap final) /\
    LevelDenotes N names (succAfter graph (heap state) true key)
      (makeHandle (constructorSchema CSucc) (W 1) i) (TreeSucc child).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof (proj1 Store) as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (succ_call_constructs_scratch graph p name fuel state key j d values final true Built Obs
    (level_denotes_view N names graph key child Child) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed Observed]]]].
  exists (count (constructorSchema CSucc) (heap state) (W 1)); split; [exact Values|];
    split; [exact Locals|]; split; [exact Constructed|]; split; [exact Observed|].
  exact (succ_after_denotes N names graph (heap state) true key child Built Obs Child Bound (fun _=>Open)).
Qed.
Print Assumptions succ_call_denotes_persistent.
Print Assumptions succ_call_denotes_scratch.
End AguaLArenaSuccCallDenotation.
