(** Parameter rows carry a name word and no level child. Their graph
    invariant needs neither a level-construction history nor a premise
    about denotation of the stored name. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLArenaWordPushInvoke AguaLArenaWordCallProtected
  AguaLArenaParamCallConstruction AguaLArenaParamLevelStores AguaLPendingPinUnary
  AguaCheckerSourceProgram AguaLPendingLevelParam.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLArenaWordPushInvoke AguaLArenaWordCallProtected
  AguaLArenaParamCallConstruction AguaLArenaParamLevelStores AguaLPendingPinUnary.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinParam.
Local Notation P := AguaCheckerSourceProgram.

Lemma verified : checkAll "param_push" "intern_param" P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.
Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "param_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ Miss 15 (heap s) key j d.
Proof.
  exact (AguaLPendingPinUnary.reached 15 "param_find" "param_push" "intern_param" (W 268435456) (W 2415919104)
    fuel initial owner k outputs args s tail verified eq_refl
    AguaLPendingLevelParam.intern_code AguaLPendingLevelParam.find_code).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "param_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "param_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CParam y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (reached _ _ _ _ _ _ _ _ Path Args) as (key & j & d & Same & Probe).
  subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (proj2 (proj2 (proj2 (proj2 Stores)))) as Store.
  unfold Closed in Off. rewrite Off in Store.
  pose proof AguaLPendingLevelParam.push_code as Push.
  destruct (word_push_persistent P "param_push" k word LevelKind (constructorSchema CParam)
    s key j d (W 1) replies t
    (paramRows (persistentLevels (lg y))) (paramRows (scratchLevels (lg y)))
    (constructor_schema_wf CParam) eq_refl Store Probe Push Run) as [_ [_ Post]].
  pose proof (word_call_protected P "param_push" k CParam s (W 0) key j d replies t
    eq_refl eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 Store))))) Probe Push Run) as Frame.
  exists (paramAfter (lg y) (heap s) false key). split.
  - apply (param_after_level_stores (lg y) (heap s) (heap t) false key Frame Stores).
    rewrite Off. exact Post.
  - split.
    + exact (physical_append_level_invariant (lg y) (heap s) false (NodeParam key)
        (decode (makeHandle (constructorSchema CParam) (W 0)
          (count (constructorSchema CParam) (heap s) (W 0))))
        Graph (level_stores_observed _ _ Stores) I).
    + unfold paramAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.
End AguaLPendingPinParam.
Print Assumptions AguaLPendingPinParam.verified AguaLPendingPinParam.reached
  AguaLPendingPinParam.target.
