(** The actual intern protocol push instruction establishes the semantic
    successor postcondition, including the caller's assigned result index. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccLevelStores AguaLArenaLevelColumnCallFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccLevelStores AguaLArenaLevelColumnCallFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccPushFull.
Local Opaque U W.
Theorem succ_push_full N names graph p name fuel state child j d r final scratch base :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph (locals state 0) child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) scratch
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  locals state 5=j -> base=makeHandle (constructorSchema CSucc) (levelTierWord scratch) (W 0) ->
  keyedProbe 7 (heap state) (levelTierWord scratch) (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ SuccFullPost N names graph child (add base (locals final 4)) (heap final).
Proof.
  intros Stores Built Obs Child Store J Base Probe Lookup; cbn [wordPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (succ_call_denotes_scratch N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Constructed [Observed Value]]]]].
    pose proof (level_column_push_scratch p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid true (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    pose proof (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 1)
      (locals state 0) j d values mid (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) eq_refl (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Call) as [_ Frame].
    assert (Mode:levelScratchOpen graph=true).
    { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
    assert (All:LevelStores (succAfter graph (heap state) true (locals state 0)) (heap mid)).
    { eapply (succ_after_level_stores graph (heap state) (heap mid) true (W 1) (locals state 0) j);
        [reflexivity|exact Stores|exact Frame|].
      rewrite Mode; exact PostStore. }

    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccFullPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_full_post_append N names graph child _ (heap state) (heap mid) true (locals state 0)
      Built Constructed All Value).
  - destruct (succ_call_denotes_persistent N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Constructed [Observed Value]]]]].
    pose proof (level_column_push_persistent p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    pose proof (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 0)
      (locals state 0) j d values mid (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Call) as [_ Frame].
    assert (Mode:levelScratchOpen graph=false).
    { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
    assert (All:LevelStores (succAfter graph (heap state) false (locals state 0)) (heap mid)).
    { eapply (succ_after_level_stores graph (heap state) (heap mid) false (W 0) (locals state 0) j);
        [reflexivity|exact Stores|exact Frame|].
      rewrite Mode; exact PostStore. }

    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccFullPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_full_post_append N names graph child _ (heap state) (heap mid) false (locals state 0)
      Built Constructed All Value).
Qed.
Print Assumptions succ_push_full.
End AguaLArenaSuccPushFull.
