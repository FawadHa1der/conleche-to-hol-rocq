(** The exact packed-plus-wide two-word append preserves the complete
    collision-aware triple store, including the other tier and slot reachability. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaFingerprintGrowth AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaFingerprintGrowth AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleAppend.
Definition triplePackedSecond kind(b c:word):=match kind with TLet=>b|TProj=>c end.
Definition tripleWideValue kind(b c:word):=match kind with TLet=>c|TProj=>b end.
Definition tripleValues kind a b c:=[packKey a(triplePackedSecond kind b c);tripleWideValue kind b c].
Definition TripleFits kind a b c:=U a<4294967296 /\U(triplePackedSecond kind b c)<4294967296.
Theorem triple_eq_law:EqbLaw tripleEq.
Proof.
 intros[[a b]c][[x y]z];unfold tripleEq;cbn[fst snd];rewrite !andb_true_iff,!eqb_spec.
 split;[intros[-> [-> ->]];reflexivity|intro E;inversion E;auto].
Qed.
Local Opaque U W packKey.
Theorem triple_new_record kind m a b c:TripleFits kind a b c->
 NewRecord(word*word*word)(constructorSchema(tripleExprConstructor kind))(TripleRecord kind)(tripleHash kind)
 (fun m t i q=>q=tripleHash kind m t i)m(tripleValues kind a b c)(a,b,c)(fnvTriple a b c)(fnvTriple a b c).
Proof.
 intros[A B]t j T Room Closed.
 assert(Low:field(constructorSchema(tripleExprConstructor kind))
 (appendRecord(constructorSchema(tripleExprConstructor kind))m t(tripleValues kind a b c)j
 (count(constructorSchema(tripleExprConstructor kind))m t)(fnvTriple a b c))t
 (count(constructorSchema(tripleExprConstructor kind))m t)(W 0)=packKey a(triplePackedSecond kind b c)).
 { rewrite append_complete_field;[reflexivity|apply constructor_schema_wf|exact Room|destruct kind;reflexivity|destruct kind;reflexivity]. }
 assert(High:field(constructorSchema(tripleExprConstructor kind))
 (appendRecord(constructorSchema(tripleExprConstructor kind))m t(tripleValues kind a b c)j
 (count(constructorSchema(tripleExprConstructor kind))m t)(fnvTriple a b c))t
 (count(constructorSchema(tripleExprConstructor kind))m t)(W 1)=tripleWideValue kind b c).
 { rewrite append_complete_field;[reflexivity|apply constructor_schema_wf|exact Room|destruct kind;reflexivity|destruct kind;reflexivity]. }
 unfold TripleRecord,tripleHash,tripleFirst,tripleSecond,tripleThird;destruct kind;
 cbn[tripleExprConstructor triplePackedSecond tripleWideValue]in *;
 unfold packedFieldLow,packedFieldHigh;rewrite Low,High,pack_key_low,pack_key_high by assumption;
 cbn[fst snd];repeat split;reflexivity.
Qed.
Theorem triple_append_persistent kind m persistent scratch a b c j d dd:
 TripleFits kind a b c->TripleStore kind m false persistent scratch->
 tripleProbe kind m(W 0)a b c=[W 0;W 0;j;d]->PushRoom(constructorSchema(tripleExprConstructor kind))m(W 0)->
 TripleStore kind(appendRecord(constructorSchema(tripleExprConstructor kind))m(W 0)(tripleValues kind a b c)j
 (count(constructorSchema(tripleExprConstructor kind))m(W 0))(fnvTriple a b c))false
 (push tripleEq persistent(a,b,c)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 0)
 (count(constructorSchema(tripleExprConstructor kind))m(W 0)))))scratch.
Proof.
 intros Fit Store Probe Room;apply append_store_persistent with
 (mt:=tripleMatch kind m(W 0)a b c)(ex:=false)(qhash:=fnvTriple a b c)(d:=d);
 [apply constructor_schema_wf|apply triple_eq_law|exact Store|apply triple_record_frame|
 apply fingerprint_key_frame|apply triple_new_record;exact Fit|apply triple_record_match|apply triple_query|
 apply triple_match_hash|exact Probe|exact Room|destruct kind;reflexivity].
Qed.
Theorem triple_append_scratch kind m on persistent scratch a b c j d dd:
 TripleFits kind a b c->TripleStore kind m on persistent scratch->
 tripleProbe kind m(W 1)a b c=[W 0;W 0;j;d]->PushRoom(constructorSchema(tripleExprConstructor kind))m(W 1)->
 TripleStore kind(appendRecord(constructorSchema(tripleExprConstructor kind))m(W 1)(tripleValues kind a b c)j
 (count(constructorSchema(tripleExprConstructor kind))m(W 1))(fnvTriple a b c))on persistent
 (push tripleEq scratch(a,b,c)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 1)
 (count(constructorSchema(tripleExprConstructor kind))m(W 1))))).
Proof.
 intros Fit Store Probe Room;apply append_store_scratch with
 (mt:=tripleMatch kind m(W 1)a b c)(ex:=false)(qhash:=fnvTriple a b c)(d:=d);
 [apply constructor_schema_wf|apply triple_eq_law|exact Store|apply triple_record_frame|
 apply fingerprint_key_frame|apply triple_new_record;exact Fit|apply triple_record_match|apply triple_query|
 apply triple_match_hash|exact Probe|exact Room|destruct kind;reflexivity].
Qed.
End AguaLArenaTripleAppend.
Print Assumptions AguaLArenaTripleAppend.triple_append_persistent.
Print Assumptions AguaLArenaTripleAppend.triple_append_scratch.
