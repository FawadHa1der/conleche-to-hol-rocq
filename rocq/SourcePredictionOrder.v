(** The exact global prediction order is the installed constant order
    reversed, including every record and every within-record position. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceInstallSkel SourceSkelPush SourceSkelAppend
 SourceRecordInstall CachedInstallDriver CachedSkelDriver SourcePredictChunk SourcePredictionAssembly SourcePredictionCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionOrder.
Import SourceInstallSkel SourcePredictChunk SourcePredictionAssembly SourcePredictionCoverage.
Definition ordered ds:=concat(map predictSlots ds).
Lemma one d:map skelName(declCSkels d [])=rev(predictSlots d).
Proof. unfold predictSlots;rewrite rev_involutive;reflexivity. Qed.
Theorem stream ds:forall sk,map skelName(fold_left(fun sk d=>declCSkels d sk)ds sk)=rev(ordered ds)++map skelName sk.
Proof.
 induction ds as[|d ds IH];intro sk;[reflexivity|].
 cbn[fold_left];rewrite IH,SourceSkelAppend.delta,map_app,one.
 change(rev(ordered ds)++(rev(predictSlots d)++map skelName sk)=rev(predictSlots d++ordered ds)++map skelName sk).
 rewrite rev_app_distr,app_assoc;reflexivity.
Qed.
Theorem installed mode fuel pins ds out:
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial=inr out->
 map ci_name(env_consts(SourceIndex.environment(CachedInstallDriver.environment out)))=rev(ordered ds).
Proof.
 intro Run;pose proof(CachedSkelDriver.install ds mode fuel pins CachedInstallDriver.initial out Run)as Skels.
 apply(f_equal(map skelName))in Skels;rewrite stream in Skels.
 change(map skelName(map ciSkel(env_consts(SourceIndex.environment(CachedInstallDriver.environment out))))=rev(ordered ds)++[])in Skels.
 rewrite SourceSkelAppend.names,app_nil_r in Skels;exact Skels.
Qed.
Lemma chunk_slots ds hash parts pair:
 slots(predictChunk ds hash parts(fst pair)(snd pair))=concat(map(fun k=>indexed k 0(namesAt ds k))(recordsOf pair)).
Proof. unfold predictChunk;rewrite slots_spec;reflexivity. Qed.
Lemma slots_chunks ds hash parts pairs:
 concat(map(fun pair=>slots(predictChunk ds hash parts(fst pair)(snd pair)))pairs)=
 concat(map(fun k=>indexed k 0(namesAt ds k))(concat(map recordsOf pairs))).
Proof.
 induction pairs;[reflexivity|cbn[map concat];rewrite chunk_slots,IHpairs,map_app,concat_app;reflexivity].
Qed.
Theorem slots_actual ds hash parts:0<parts->
 globalSlots(assemble(predictions ds hash parts))=concat(map(fun k=>indexed k 0(namesAt ds k))(seq 0(length ds))).
Proof.
 intro Parts;rewrite(proj2(assembled(predictions ds hash parts)(consistent ds hash parts))).
 unfold predictions;rewrite map_map,slots_chunks,chunks by exact Parts;reflexivity.
Qed.
Lemma indexed_names k ns:forall j,map fst(indexed k j ns)=ns.
Proof. induction ns;intro j;[reflexivity|cbn[indexed map fst];rewrite IHns;reflexivity]. Qed.
Lemma all_names ds ks:map fst(concat(map(fun k=>indexed k 0(namesAt ds k))ks))=concat(map(namesAt ds)ks).
Proof. induction ks;[reflexivity|cbn[map concat];rewrite map_app,indexed_names,IHks;reflexivity]. Qed.
Lemma declaration_names ds:map(namesAt ds)(seq 0(length ds))=map predictSlots ds.
Proof.
 induction ds as[|d ds IH];[reflexivity|].
 cbn[length seq map namesAt nth_error];rewrite sequence_succ,map_map;f_equal;exact IH.
Qed.
Theorem names_actual ds hash parts:0<parts->
 map fst(globalSlots(assemble(predictions ds hash parts)))=ordered ds.
Proof. intro Parts;rewrite(slots_actual ds hash parts Parts),all_names,declaration_names;reflexivity. Qed.
End SourcePredictionOrder.
Print Assumptions SourcePredictionOrder.installed.
Print Assumptions SourcePredictionOrder.slots_actual.
Print Assumptions SourcePredictionOrder.names_actual.
