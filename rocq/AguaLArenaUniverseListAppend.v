(** Three-word universe-list records preserve the full cons relation. The actual
    pool word sequence and its fingerprint are carried through the concrete append. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaFingerprintGrowth AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaPoolReadback
  AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch AguaLArenaUniverseListRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaFingerprintGrowth AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaPoolReadback
  AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch AguaLArenaUniverseListRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListAppend.
Local Opaque U W universeListHash.
Theorem universe_list_new_record m o l : NewRecord (list word) (constructorSchema CLevels) UniverseListConsRecord
  universeListStoredHash (fun m t i q=>q=universeListStoredHash m t i) m
  [o;l;universeListHash (poolWords m o l)] (poolWords m o l)
  (universeListHash (poolWords m o l)) (universeListHash (poolWords m o l)).
Proof.
  intros t j T Room Closed.
  set (after:=appendRecord (constructorSchema CLevels) m t [o;l;universeListHash (poolWords m o l)] j
    (count (constructorSchema CLevels) m t) (universeListHash (poolWords m o l))).
  assert (Fields:forall f,U f<3 -> field (constructorSchema CLevels) after t (count (constructorSchema CLevels) m t) f=
    getD (W 0) [o;l;universeListHash (poolWords m o l)] (U f)).
  { intros f F; unfold after; apply append_complete_field;
      [apply constructor_schema_wf|exact Room|exact F|reflexivity]. }
  assert (Pool:poolWords after o l=poolWords m o l).
  { apply pool_words_arrays_frame; unfold after; apply append_array_frame;
      intro E; apply (f_equal arr) in E; discriminate. }
  unfold UniverseListConsRecord,universeListRecord,universeListStoredHash; cbn [fst snd].
  rewrite (Fields (W 0) eq_refl),(Fields (W 1) eq_refl),(Fields (W 2) eq_refl).
  change ((poolWords after o l=poolWords m o l /\
    universeListHash(poolWords m o l)=universeListHash(poolWords m o l)) /\
    universeListHash(poolWords m o l)=universeListHash(poolWords m o l) /\
    universeListHash(poolWords m o l)=universeListHash(poolWords m o l)).
  rewrite Pool; repeat split; reflexivity.
Qed.
Theorem universe_list_append_persistent m persistent scratch o l j d dd :
  UniverseListStore m false persistent scratch -> universeListProbe m (W 0) o l=[W 0;W 0;j;d] ->
  PushRoom (constructorSchema CLevels) m (W 0) ->
  UniverseListStore
    (appendRecord (constructorSchema CLevels) m (W 0) [o;l;universeListHash (poolWords m o l)] j
      (count (constructorSchema CLevels) m (W 0)) (universeListHash (poolWords m o l))) false
    (push universeListEq persistent (poolWords m o l) dd
      (decode (makeHandle (constructorSchema CLevels) (W 0) (count (constructorSchema CLevels) m (W 0))))) scratch.
Proof.
  intros Store Probe Room; apply append_store_persistent with
    (mt:=fun i=>universeListMatchValue m (W 0) i o l (universeListHash (poolWords m o l)))
    (ex:=false) (qhash:=universeListHash (poolWords m o l)) (d:=d);
    [apply constructor_schema_wf|exact universe_list_eq_law|exact Store|apply universe_list_record_frame|
     apply fingerprint_key_frame|apply universe_list_new_record|apply universe_list_match|apply universe_list_query|
     intros i Match;exact (universe_list_match_hash m (W 0) i o l _ Match)|exact Probe|exact Room|reflexivity].
Qed.
Theorem universe_list_append_scratch m on persistent scratch o l j d dd :
  UniverseListStore m on persistent scratch -> universeListProbe m (W 1) o l=[W 0;W 0;j;d] ->
  PushRoom (constructorSchema CLevels) m (W 1) ->
  UniverseListStore
    (appendRecord (constructorSchema CLevels) m (W 1) [o;l;universeListHash (poolWords m o l)] j
      (count (constructorSchema CLevels) m (W 1)) (universeListHash (poolWords m o l))) on
    persistent (push universeListEq scratch (poolWords m o l) dd
      (decode (makeHandle (constructorSchema CLevels) (W 1) (count (constructorSchema CLevels) m (W 1))))).
Proof.
  intros Store Probe Room; apply append_store_scratch with
    (mt:=fun i=>universeListMatchValue m (W 1) i o l (universeListHash (poolWords m o l)))
    (ex:=false) (qhash:=universeListHash (poolWords m o l)) (d:=d);
    [apply constructor_schema_wf|exact universe_list_eq_law|exact Store|apply universe_list_record_frame|
     apply fingerprint_key_frame|apply universe_list_new_record|apply universe_list_match|apply universe_list_query|
     intros i Match;exact (universe_list_match_hash m (W 1) i o l _ Match)|exact Probe|exact Room|reflexivity].
Qed.
Print Assumptions universe_list_new_record.
Print Assumptions universe_list_append_persistent.
Print Assumptions universe_list_append_scratch.
End AguaLArenaUniverseListAppend.
