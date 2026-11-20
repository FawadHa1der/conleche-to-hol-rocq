(** Complete universe-list stores include the actual column58 metadata, with
    exact preservation by separate writes and original fingerprint growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaColumns AguaLArenaWriteRecord AguaLArenaStoreObservation AguaLArenaColumnStore
 AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaColumns AguaLArenaWriteRecord AguaLArenaStoreObservation AguaLArenaColumnStore
 AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListColumnStore.
Definition UniverseListColumns m on persistent scratch:=UniverseListStore m on persistent scratch /\
 ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)m(W 0)persistent /\
 ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)m(W 1)scratch.
Local Opaque U W.
Theorem universe_list_column_store m t i v on persistent scratch:
 UniverseListStore m on persistent scratch->UniverseListStore(set64 m(tierA 58 t)i v)on persistent scratch.
Proof.
 intro Rel;pose proof(column_observation(constructorSchema CLevels)m 58 t i v ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Obs.
 assert(Pool:forall o l,poolWords(set64 m(tierA 58 t)i v)o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply words_set64_other;intro E;apply(f_equal arr)in E;discriminate. }
 apply observed_store with(m:=m);[exact Obs| | | |exact Rel].
 - intros u j key;unfold UniverseListConsRecord,universeListRecord.
   rewrite !(observed_field _ _ _ _ _ _ Obs),Pool;auto.
 - intros u j;unfold universeListStoredHash;apply observed_field;exact Obs.
 - intros u j key;unfold universeListStoredHash;rewrite !(observed_field _ _ _ _ _ _ Obs);auto.
Qed.
Theorem universe_list_growth m mf on persistent scratch tier:U tier<2->UniverseListStore m on persistent scratch->
 growModel 40 Fingerprint tier m=Some mf->UniverseListStore mf on persistent scratch.
Proof.
 intros Tier Store Run;exact(fingerprint_growth_store(list word)word LevelsKind(constructorSchema CLevels)
 universeListEq UniverseListConsRecord universeListStoredHash m mf on persistent scratch tier(constructor_schema_wf CLevels)
 Tier universe_list_record_frame Store Run).
Qed.
End AguaLArenaUniverseListColumnStore.
Print Assumptions AguaLArenaUniverseListColumnStore.universe_list_column_store.
Print Assumptions AguaLArenaUniverseListColumnStore.universe_list_growth.
