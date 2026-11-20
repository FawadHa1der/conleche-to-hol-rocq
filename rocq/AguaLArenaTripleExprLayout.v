(** The pinned let/projection two-word layouts and three-field fingerprint.
    Projection indices remain full-width words; only their packed fields narrow. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPairFields
 AguaLArenaGrowHash AguaLArenaFingerprintGrowth AguaLArenaExprGraph.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPairFields
 AguaLArenaGrowHash AguaLArenaFingerprintGrowth AguaLArenaExprGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleExprLayout.
Inductive tripleExprKind:=TLet|TProj.
Definition tripleExprConstructor k:=match k with TLet=>CLet|TProj=>CProj end.
Definition tripleExprNode k a b c:=match k with TLet=>NodeLet a b c|TProj=>NodeProj a b c end.
Definition tripleExprRows k rows:=match k with TLet=>letRows rows|TProj=>projRows rows end.
Definition tripleFirst k m t i:=packedFieldLow(constructorSchema(tripleExprConstructor k))m t i.
Definition tripleSecond k m t i:=match k with
 |TLet=>packedFieldHigh(constructorSchema CLet)m t i|TProj=>field(constructorSchema CProj)m t i(W 1)end.
Definition tripleThird k m t i:=match k with
 |TLet=>field(constructorSchema CLet)m t i(W 1)|TProj=>packedFieldHigh(constructorSchema CProj)m t i end.
Definition tripleEq(a b:word*word*word):=eqb(fst(fst a))(fst(fst b))&&
 (eqb(snd(fst a))(snd(fst b))&&eqb(snd a)(snd b)).
Definition fnvTriple a b c:=mul(evalBin BXor(fnvPair a b)c)fnvPrime.
Definition fnvTripleExpr a b c:=Binary BMul(Binary BXor(fnvPairExpr a b)c)(Const fnvPrime).
Definition TripleRecord k m t i(key:word*word*word):=
 tripleFirst k m t i=fst(fst key) /\tripleSecond k m t i=snd(fst key) /\tripleThird k m t i=snd key.
Definition tripleHash k m t i:=fnvTriple(tripleFirst k m t i)(tripleSecond k m t i)(tripleThird k m t i).
Definition tripleMatch k m t a b c i:=eqb(tripleFirst k m t i)a&&(eqb(tripleSecond k m t i)b&&eqb(tripleThird k m t i)c).
Definition TripleTier k m t rows:=TierRelation(word*word*word)word ExprKind(constructorSchema(tripleExprConstructor k))
 tripleEq(TripleRecord k)(tripleHash k)(fun m t i key=>key=tripleHash k m t i)m t rows.
Definition TripleStore k m on persistent scratch:=FingerprintStore(word*word*word)word ExprKind
 (constructorSchema(tripleExprConstructor k))tripleEq(TripleRecord k)(tripleHash k)m on persistent scratch.
Definition tripleProbe k m t a b c:=storeProbe(constructorSchema(tripleExprConstructor k))m t(tripleMatch k m t a b c)
 false(fnvTriple a b c)(fnvTriple a b c).
Local Opaque U W.
Theorem triple_record_frame k:RecordFrame(word*word*word)(constructorSchema(tripleExprConstructor k))(TripleRecord k)(tripleHash k).
Proof.
 intros m mf t i Outside Fields;destruct k;unfold TripleRecord,tripleHash,tripleFirst,tripleSecond,tripleThird;
 cbn[tripleExprConstructor]in *;unfold packedFieldLow,packedFieldHigh;
 rewrite !(Fields(W 0)eq_refl),!(Fields(W 1)eq_refl);auto.
Qed.
Theorem triple_record_match k m t a b c:RecordMatch(word*word*word)(TripleRecord k)(tripleMatch k m t a b c)m t(a,b,c).
Proof.
 intros i[[x y]z][A[B C]];unfold tripleMatch;cbn[fst snd]in A,B,C.
 rewrite A,B,C,!andb_true_iff,!eqb_spec;split;[intros[-> [-> ->]];reflexivity|intro E;inversion E;auto].
Qed.
Theorem triple_match_hash k m t a b c i:tripleMatch k m t a b c i=true->tripleHash k m t i=fnvTriple a b c.
Proof.
 unfold tripleMatch,tripleHash;rewrite !andb_true_iff,!eqb_spec;intros[-> [-> ->]];reflexivity.
Qed.
Theorem triple_query k m t a b c:QueryKey(fun m t i key=>key=tripleHash k m t i)(tripleMatch k m t a b c)m t false(fnvTriple a b c).
Proof.
 intros i key Key;split;[intro Hit;rewrite Key;apply triple_match_hash;exact Hit|discriminate].
Qed.
Theorem triple_probe_hit k m t rows a b c i j d:
 TripleTier k m t rows->TierLayout(constructorSchema(tripleExprConstructor k))m t->
 tripleProbe k m t a b c=[W 1;i;j;d]->
 find tripleEq rows(a,b,c)=Some(decode(makeHandle(constructorSchema(tripleExprConstructor k))t i)).
Proof.
 intros Rel Layout Hit;eapply store_probe_hit;
 [exact Rel|exact Layout|apply triple_record_match|apply triple_query|exact Hit].
Qed.
Theorem triple_probe_miss k m t rows a b c j d:
 TripleTier k m t rows->TierLayout(constructorSchema(tripleExprConstructor k))m t->
 tripleProbe k m t a b c=[W 0;W 0;j;d]->find tripleEq rows(a,b,c)=None.
Proof.
 intros Rel Layout Miss;eapply store_probe_miss;
 [exact Rel|exact Layout|apply triple_record_match|apply triple_query|apply triple_match_hash|exact Miss].
Qed.
End AguaLArenaTripleExprLayout.
Print Assumptions AguaLArenaTripleExprLayout.triple_probe_hit.
Print Assumptions AguaLArenaTripleExprLayout.triple_probe_miss.
