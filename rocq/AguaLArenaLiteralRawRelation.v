(** Complete shared CLit cons tables retain both discriminator classes
    with exact pool-word keys and independent collision fingerprints. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame AguaLArenaFingerprintGrowth
 AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaLiteralMatch AguaLArenaLiteralRawRecord.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame AguaLArenaFingerprintGrowth
 AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaLiteralMatch AguaLArenaLiteralRawRecord.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawRelation.
Definition literalRawStoredHash m t i:=field(constructorSchema CLit)m t i(W 3).
Definition LiteralRawTier m t tb:=TierRelation literalRawKey word ExprKind(constructorSchema CLit)
 literalRawEq LiteralRawRecord literalRawStoredHash(fun m t i q=>q=literalRawStoredHash m t i)m t tb.
Definition LiteralRawStore m on persistent scratch:=FingerprintStore literalRawKey word ExprKind(constructorSchema CLit)
 literalRawEq LiteralRawRecord literalRawStoredHash m on persistent scratch.
Definition literalRawProbe kind m t o l:=let h:=literalRawHash(kind,poolWords m o l)in
 storeProbe(constructorSchema CLit)m t(fun i=>literalMatchValue kind m t i o l h)false h h.
Local Opaque U W.
Theorem literal_raw_record_frame:RecordFrame literalRawKey(constructorSchema CLit)LiteralRawRecord literalRawStoredHash.
Proof.
 intros m mf t i Outside Fields;destruct(pool_outside(constructorSchema CLit)m mf ltac:(discriminate)ltac:(discriminate)Outside)as[Low High].
 unfold LiteralRawRecord,literalRawStoredHash.
 rewrite !(Fields(W 0)eq_refl),!(Fields(W 1)eq_refl),!(Fields(W 2)eq_refl),!(Fields(W 3)eq_refl).
 rewrite(pool_words_arrays_frame m mf _ _ Low High);auto.
Qed.
Theorem literal_raw_match kind m t o l:RecordMatch literalRawKey LiteralRawRecord
 (fun i=>literalMatchValue kind m t i o l(literalRawHash(kind,poolWords m o l)))m t(kind,poolWords m o l).
Proof. intros i key Record;exact(literal_raw_record_match kind m t i o l key Record). Qed.
Theorem literal_raw_match_hash kind m t i o l h:literalMatchValue kind m t i o l h=true->literalRawStoredHash m t i=h.
Proof. unfold literalMatchValue,literalRawStoredHash;rewrite !andb_true_iff,!X64Words.eqb_spec;tauto. Qed.
Theorem literal_raw_query kind m t o l h:QueryKey(fun m t i key=>key=literalRawStoredHash m t i)
 (fun i=>literalMatchValue kind m t i o l h)m t false h.
Proof. intros i key Key;split;[intro Hit;rewrite Key;exact(literal_raw_match_hash _ _ _ _ _ _ _ Hit)|discriminate]. Qed.
Theorem literal_raw_probe_hit kind m t tb o l i j d:LiteralRawTier m t tb->TierLayout(constructorSchema CLit)m t->
 literalRawProbe kind m t o l=[W 1;i;j;d]->find literalRawEq tb(kind,poolWords m o l)=Some(decode(makeHandle(constructorSchema CLit)t i)).
Proof. intros Rel Layout Hit;eapply store_probe_hit;[exact Rel|exact Layout|apply literal_raw_match|apply literal_raw_query|exact Hit]. Qed.
Theorem literal_raw_probe_miss kind m t tb o l j d:LiteralRawTier m t tb->TierLayout(constructorSchema CLit)m t->
 literalRawProbe kind m t o l=[W 0;W 0;j;d]->find literalRawEq tb(kind,poolWords m o l)=None.
Proof.
 intros Rel Layout Miss;eapply store_probe_miss;
 [exact Rel|exact Layout|apply literal_raw_match|apply literal_raw_query|
 intros i Match;exact(literal_raw_match_hash _ _ _ _ _ _ _ Match)|exact Miss].
Qed.
End AguaLArenaLiteralRawRelation.
Print Assumptions AguaLArenaLiteralRawRelation.literal_raw_probe_hit.
Print Assumptions AguaLArenaLiteralRawRelation.literal_raw_probe_miss.
