(** Shared natural/string literal records append exact discriminator,
    word-sequence and hash fields while preserving the complete cons store. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore AguaLArenaFingerprintGrowth
 AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaLiteralMatch AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore AguaLArenaFingerprintGrowth
 AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaLiteralMatch AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawAppend.
Local Opaque U W literalRawHash.
Theorem literal_raw_new_record kind m o l:NewRecord literalRawKey(constructorSchema CLit)LiteralRawRecord
 literalRawStoredHash(fun m t i q=>q=literalRawStoredHash m t i)m
 [kind;o;l;literalRawHash(kind,poolWords m o l)](kind,poolWords m o l)
 (literalRawHash(kind,poolWords m o l))(literalRawHash(kind,poolWords m o l)).
Proof.
 intros t j T Room Closed.
 set(after:=appendRecord(constructorSchema CLit)m t[kind;o;l;literalRawHash(kind,poolWords m o l)]j
 (count(constructorSchema CLit)m t)(literalRawHash(kind,poolWords m o l))).
 assert(Fields:forall f,U f<4->field(constructorSchema CLit)after t(count(constructorSchema CLit)m t)f=
 getD(W 0)[kind;o;l;literalRawHash(kind,poolWords m o l)](U f)).
 { intros f F;unfold after;apply append_complete_field;[apply constructor_schema_wf|exact Room|exact F|reflexivity]. }
 assert(Pool:poolWords after o l=poolWords m o l).
 { apply pool_words_arrays_frame;unfold after;apply append_array_frame;intro E;apply(f_equal arr)in E;discriminate. }
 unfold LiteralRawRecord,literalRawStoredHash;cbn[fst snd].
 rewrite(Fields(W 0)eq_refl),(Fields(W 1)eq_refl),(Fields(W 2)eq_refl),(Fields(W 3)eq_refl).
 change((kind=kind /\poolWords after o l=poolWords m o l /\literalRawHash(kind,poolWords m o l)=literalRawHash(kind,poolWords m o l)) /\
 literalRawHash(kind,poolWords m o l)=literalRawHash(kind,poolWords m o l) /\literalRawHash(kind,poolWords m o l)=literalRawHash(kind,poolWords m o l)).
 rewrite Pool;repeat split;reflexivity.
Qed.
Theorem literal_raw_append_persistent kind m persistent scratch o l j d dd:
 LiteralRawStore m false persistent scratch->literalRawProbe kind m(W 0)o l=[W 0;W 0;j;d]->PushRoom(constructorSchema CLit)m(W 0)->
 LiteralRawStore(appendRecord(constructorSchema CLit)m(W 0)[kind;o;l;literalRawHash(kind,poolWords m o l)]j
 (count(constructorSchema CLit)m(W 0))(literalRawHash(kind,poolWords m o l)))false
 (push literalRawEq persistent(kind,poolWords m o l)dd(decode(makeHandle(constructorSchema CLit)(W 0)(count(constructorSchema CLit)m(W 0)))))scratch.
Proof.
 intros Store Probe Room;apply append_store_persistent with(mt:=fun i=>literalMatchValue kind m(W 0)i o l(literalRawHash(kind,poolWords m o l)))
 (ex:=false)(qhash:=literalRawHash(kind,poolWords m o l))(d:=d);
 [apply constructor_schema_wf|exact literal_raw_eq_law|exact Store|apply literal_raw_record_frame|
 apply fingerprint_key_frame|apply literal_raw_new_record|apply literal_raw_match|apply literal_raw_query|
 intros i Match;exact(literal_raw_match_hash _ _ _ _ _ _ _ Match)|exact Probe|exact Room|reflexivity].
Qed.
Theorem literal_raw_append_scratch kind m on persistent scratch o l j d dd:
 LiteralRawStore m on persistent scratch->literalRawProbe kind m(W 1)o l=[W 0;W 0;j;d]->PushRoom(constructorSchema CLit)m(W 1)->
 LiteralRawStore(appendRecord(constructorSchema CLit)m(W 1)[kind;o;l;literalRawHash(kind,poolWords m o l)]j
 (count(constructorSchema CLit)m(W 1))(literalRawHash(kind,poolWords m o l)))on persistent
 (push literalRawEq scratch(kind,poolWords m o l)dd(decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)m(W 1))))).
Proof.
 intros Store Probe Room;apply append_store_scratch with(mt:=fun i=>literalMatchValue kind m(W 1)i o l(literalRawHash(kind,poolWords m o l)))
 (ex:=false)(qhash:=literalRawHash(kind,poolWords m o l))(d:=d);
 [apply constructor_schema_wf|exact literal_raw_eq_law|exact Store|apply literal_raw_record_frame|
 apply fingerprint_key_frame|apply literal_raw_new_record|apply literal_raw_match|apply literal_raw_query|
 intros i Match;exact(literal_raw_match_hash _ _ _ _ _ _ _ Match)|exact Probe|exact Room|reflexivity].
Qed.
End AguaLArenaLiteralRawAppend.
Print Assumptions AguaLArenaLiteralRawAppend.literal_raw_append_persistent.
Print Assumptions AguaLArenaLiteralRawAppend.literal_raw_append_scratch.
