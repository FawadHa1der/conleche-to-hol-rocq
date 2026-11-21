(** Fine dependency chunks compute the scheduler's complete initial count
    reference array from recDeps. This is the ordered result assembly;
    concurrent task completion and native allocation remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePredictionCoverage SourceDependencyArrayAssembly
 SourceInstallDependencyCounts SourceSchedulerCountArray SourceTypedRefProtocol SourceInstallChunkInitialization.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyCountAssembly.
Module P:=SourcePredictionCoverage.
Module D:=SourceInstallDependencyCounts.
Module C:=SourceSchedulerCountArray.
Definition values hash base gate ds n:=map(D.value hash base gate ds)(seq 0 n).
Definition run hash base gate ds n fine:=concat(map(fun pair=>D.refs hash base gate ds(fst pair)(snd pair))(P.chunkBounds n fine)).
Theorem exact hash base gate ds n fine:0<fine->run hash base gate ds n fine=C.initial(values hash base gate ds n).
Proof.
 intro Fine;change(concat(map(fun pair=>map(@SourceTypedRefProtocol.initial nat nat)(map(D.value hash base gate ds)(seq(fst pair)(snd pair-fst pair))))(P.chunkBounds n fine))=
 map(@SourceTypedRefProtocol.initial nat nat)(map(D.value hash base gate ds)(seq 0 n))).
 assert(Chunks:map(fun pair=>map(@SourceTypedRefProtocol.initial nat nat)(map(D.value hash base gate ds)(seq(fst pair)(snd pair-fst pair))))(P.chunkBounds n fine)=
 map(fun pair=>map(fun k=>@SourceTypedRefProtocol.initial nat nat(D.value hash base gate ds k))(P.recordsOf pair))(P.chunkBounds n fine)).
 {apply map_ext;intro pair;rewrite map_map;reflexivity. }
 rewrite Chunks,<-map_map,SourceDependencyArrayAssembly.mapped_concat,(P.chunks n fine Fine),map_map;reflexivity.
Qed.
Theorem ready hash base gate ds n fine:0<fine->C.Ready(values hash base gate ds n)(run hash base gate ds n fine).
Proof. intro Fine;rewrite(exact hash base gate ds n fine Fine);apply C.initial_ready. Qed.
Theorem size hash base gate ds n fine:0<fine->length(run hash base gate ds n fine)=n.
Proof.
 intro Fine;rewrite(exact hash base gate ds n fine Fine);unfold C.initial,values;rewrite !length_map,length_seq;reflexivity.
Qed.
Theorem source hash base gate ds jobs:
 C.Ready(values hash base gate ds(length ds))(run hash base gate ds(length ds)(SourceInstallChunkInitialization.fineParts jobs)).
Proof. apply ready;apply SourceInstallChunkInitialization.fine_positive. Qed.
End SourceDependencyCountAssembly.
Print Assumptions SourceDependencyCountAssembly.source.
