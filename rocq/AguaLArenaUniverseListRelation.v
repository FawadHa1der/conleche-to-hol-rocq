(** Full collision-safe list tables retain exact word-sequence keys and
    cached FNV fingerprints, with no assumption of hash injectivity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame
 AguaLArenaFingerprintGrowth AguaLArenaNamePoolBytes AguaLArenaPoolReadback AguaLArenaNameStringRecord
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame
 AguaLArenaFingerprintGrowth AguaLArenaNamePoolBytes AguaLArenaPoolReadback AguaLArenaNameStringRecord
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch.
Unset Implicit Arguments.
Module AguaLArenaUniverseListRelation.
Definition universeListStoredHash m t i:=field(constructorSchema CLevels)m t i(W 2).
Definition UniverseListTier m t tb:=TierRelation(list word)word LevelsKind(constructorSchema CLevels)
 universeListEq UniverseListConsRecord universeListStoredHash(fun m t i q=>q=universeListStoredHash m t i)m t tb.
Definition UniverseListStore m on persistent scratch:=FingerprintStore(list word)word LevelsKind(constructorSchema CLevels)
 universeListEq UniverseListConsRecord universeListStoredHash m on persistent scratch.
Definition universeListProbe m t o l:=let h:=universeListHash(poolWords m o l)in
 storeProbe(constructorSchema CLevels)m t(fun i=>universeListMatchValue m t i o l h)false h h.
Theorem pool_words_arrays_frame m mf o l:words mf(tier0 0)=words m(tier0 0)->
 words mf(Tiered 0 true)=words m(Tiered 0 true)->poolWords mf o l=poolWords m o l.
Proof.
 intros Low High;apply nat_words_injective;rewrite <- !name_pool_bytes_words;apply name_pool_bytes_frame;assumption.
Qed.
Local Opaque U W.
Theorem universe_list_record_frame:RecordFrame(list word)(constructorSchema CLevels)UniverseListConsRecord universeListStoredHash.
Proof.
 intros m mf t i Outside Fields;destruct(pool_outside(constructorSchema CLevels)m mf ltac:(discriminate)ltac:(discriminate)Outside)as[Low High].
 unfold UniverseListConsRecord,universeListRecord,universeListStoredHash.
 rewrite !(Fields(W 0)eq_refl),!(Fields(W 1)eq_refl),!(Fields(W 2)eq_refl).
 rewrite(pool_words_arrays_frame m mf _ _ Low High);auto.
Qed.
Theorem universe_list_match m t o l:RecordMatch(list word)UniverseListConsRecord
 (fun i=>universeListMatchValue m t i o l(universeListHash(poolWords m o l)))m t(poolWords m o l).
Proof. intros i key Record;exact(universe_list_record_match m t i o l key Record). Qed.
Theorem universe_list_match_hash m t i o l h:universeListMatchValue m t i o l h=true->universeListStoredHash m t i=h.
Proof. unfold universeListMatchValue,universeListStoredHash;rewrite !andb_true_iff,!X64Words.eqb_spec;tauto. Qed.
Theorem universe_list_query m t o l h:QueryKey(fun m t i key=>key=universeListStoredHash m t i)
 (fun i=>universeListMatchValue m t i o l h)m t false h.
Proof. intros i key Key;split;[intro Hit;rewrite Key;exact(universe_list_match_hash _ _ _ _ _ _ Hit)|discriminate]. Qed.
Theorem universe_list_probe_hit m t tb o l i j d:UniverseListTier m t tb->TierLayout(constructorSchema CLevels)m t->
 universeListProbe m t o l=[W 1;i;j;d]->find universeListEq tb(poolWords m o l)=Some(decode(makeHandle(constructorSchema CLevels)t i)).
Proof. intros Rel Layout Hit;eapply store_probe_hit;[exact Rel|exact Layout|apply universe_list_match|apply universe_list_query|exact Hit]. Qed.
Theorem universe_list_probe_miss m t tb o l j d:UniverseListTier m t tb->TierLayout(constructorSchema CLevels)m t->
 universeListProbe m t o l=[W 0;W 0;j;d]->find universeListEq tb(poolWords m o l)=None.
Proof.
 intros Rel Layout Miss;eapply store_probe_miss;
 [exact Rel|exact Layout|apply universe_list_match|apply universe_list_query|
 intros i Match;exact(universe_list_match_hash _ _ _ _ _ _ Match)|exact Miss].
Qed.
Theorem universe_list_tier_observed m t rows:UniverseListTier m t rows->UniverseListTierObserved rows m t.
Proof. intros[Count[_[_[Fields Rest]]]];constructor;[exact Count|intros i key Row;exact(proj1(Fields _ _ Row))]. Qed.
Theorem universe_list_store_observed graph m:
 UniverseListStore m(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->UniverseListsObserved graph m.
Proof. intros[_[Open[P[S Rest]]]];split;[exact Open|];split;apply universe_list_tier_observed;assumption. Qed.
End AguaLArenaUniverseListRelation.
Print Assumptions AguaLArenaUniverseListRelation.universe_list_probe_hit.
Print Assumptions AguaLArenaUniverseListRelation.universe_list_probe_miss.
