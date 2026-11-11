(** The actual intern protocol push instruction establishes the semantic
    successor postcondition, including the caller's assigned result index. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSuccSemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSuccSemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccPushSemantic.
Local Opaque U W.
Theorem succ_push_semantic N names graph p name fuel state child j d r final scratch base :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph (locals state 0) child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) scratch
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  locals state 5=j -> base=makeHandle (constructorSchema CSucc) (levelTierWord scratch) (W 0) ->
  keyedProbe 7 (heap state) (levelTierWord scratch) (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ SuccPost N names graph child (add base (locals final 4)) (heap final).
Proof.
  intros Built Obs Child Store J Base Probe Lookup; cbn [wordPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (succ_call_denotes_scratch N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Constructed [Observed Value]]]]].
    pose proof (level_column_push_scratch p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid true (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_post_append N names graph child _ (heap state) (heap mid) true (locals state 0) true
      Built Constructed Observed PostStore Value).
  - destruct (succ_call_denotes_persistent N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Constructed [Observed Value]]]]].
    pose proof (level_column_push_persistent p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_post_append N names graph child _ (heap state) (heap mid) false (locals state 0) false
      Built Constructed Observed PostStore Value).
Qed.
Print Assumptions succ_push_semantic.
End AguaLArenaSuccPushSemantic.
