(** One structural obligation remains at a reached successor push.
    The child must have a view in the pre-call level graph. The probe,
    table update, metadata and preservation follow from the execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaSuccCallConstruction AguaLArenaSuccLevelStores AguaLPendingPinUnary
  AguaCheckerSourceProgram AguaLPendingLevelSucc.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaSuccCallConstruction AguaLArenaSuccLevelStores AguaLPendingPinUnary.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinSucc.
Local Notation P := AguaCheckerSourceProgram.

Lemma verified : checkAll "succ_push" "intern_succ" P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.
Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "succ_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ Miss 7 (heap s) key j d.
Proof.
  exact (AguaLPendingPinUnary.reached 7 "succ_find" "succ_push" "intern_succ" (W 67108864) (W 2214592512)
    fuel initial owner k outputs args s tail verified eq_refl
    AguaLPendingLevelSucc.intern_code AguaLPendingLevelSucc.find_code).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "succ_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "succ_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y ->
  (forall key j, tail = [key;j] -> LevelPresent (lg y) key) ->
  Target CSucc y (heap t).
Proof.
  intros Path Args Run [Before _] Off Child.
  destruct (reached _ _ _ _ _ _ _ _ Path Args) as (key & j & d & Same & Probe).
  specialize (Child key j Same). subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (proj1 (proj2 Stores)) as Store.
  unfold Closed in Off. rewrite Off in Store.
  pose proof AguaLPendingLevelSucc.push_code as Push.
  destruct (level_column_push_persistent P "succ_push" k LevelKind (constructorSchema CSucc)
    55 arenaTagTable s key j d replies t
    (succRows (persistentLevels (lg y))) (succRows (scratchLevels (lg y)))
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) Store Probe Push Run) as [_ [_ Post]].
  destruct (level_column_call_frame P "succ_push" k (constructorSchema CSucc)
    55 arenaTagTable s (W 0) key j d replies t
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) eq_refl
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Push Run) as [_ Frame].
  exists (succAfter (lg y) (heap s) false key). split.
  - apply (succ_after_level_stores (lg y) (heap s) (heap t) false (W 0) key j
      eq_refl Stores Frame).
    rewrite Off. exact Post.
  - split.
    + exact (physical_append_level_invariant (lg y) (heap s) false (NodeSucc key)
        (decode (makeHandle (constructorSchema CSucc) (W 0)
          (count (constructorSchema CSucc) (heap s) (W 0))))
        Graph (level_stores_observed _ _ Stores) Child).
    + unfold succAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.
End AguaLPendingPinSucc.
Print Assumptions AguaLPendingPinSucc.verified AguaLPendingPinSucc.reached
  AguaLPendingPinSucc.target.
