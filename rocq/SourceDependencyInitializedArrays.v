(** The completed fine-task coordinator feeds the driver's actual packet
    fold. Its resulting counts, free record states and edges are exactly
    the arrays used by the established scheduler initialization proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDependencyChunkValues SourceDependencyPacketAssembly
 SourceDependencyFineTasks SourceDependencyFineCompleted SourceDependencyFineResults
 SourcePredictionCoverage SourceInstallChunkInitialization SourceInstallDependencyCounts
 SourceDependencyCountAssembly SourceDependencyEdgeAssembly SourceSchedulerCountArray.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyInitializedArrays.
Module V:=SourceDependencyChunkValues.
Module A:=SourceDependencyPacketAssembly.
Module T:=SourceDependencyFineTasks.
Module F:=SourceDependencyFineResults.
Module P:=SourcePredictionCoverage.
Module J:=SourceInstallChunkInitialization.
Module D:=SourceInstallDependencyCounts.
Module C:=SourceDependencyCountAssembly.
Module E:=SourceDependencyEdgeAssembly.
Section Source.
Context(Value:Type).
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Declaration).
Definition packet n parts(pair:nat*nat):A.Packet Value:=V.run Value hash base gate ds n parts(fst pair)(snd pair).
Definition assembled n parts fine:=A.run Value(map Some(map(packet n parts)(P.chunkBounds n fine))).
Theorem projections n parts fine:assembled n parts fine=
 (C.run hash base gate ds n fine,J.records Value n fine,E.edges hash base gate ds n parts fine).
Proof.
 unfold assembled;rewrite A.exact;unfold A.projected;rewrite !map_map.
 assert(Counts:map(fun pair=>fst(fst(packet n parts pair)))(P.chunkBounds n fine)=
 map(fun pair=>D.refs hash base gate ds(fst pair)(snd pair))(P.chunkBounds n fine)).
 {apply map_ext;intro pair;unfold packet;rewrite V.exact;reflexivity. }
 assert(States:map(fun pair=>snd(fst(packet n parts pair)))(P.chunkBounds n fine)=
 map(fun pair=>repeat(V.Free Value)(snd pair-fst pair))(P.chunkBounds n fine)).
 {apply map_ext;intro pair;unfold packet;rewrite V.exact;reflexivity. }
 assert(Edges:map(fun pair=>snd(packet n parts pair))(P.chunkBounds n fine)=E.edges hash base gate ds n parts fine).
 {unfold E.edges;apply map_ext;intro pair;unfold packet;rewrite V.exact;reflexivity. }
 rewrite Counts,States,Edges;reflexivity.
Qed.
Definition returned n fine(s:T.State(nat*nat)(A.Packet Value)):=
 A.run Value(F.run(A.Packet Value)(length(P.chunkBounds n fine))(T.gathered _ _ s)).
Theorem tasks n parts fine jobs s:0<jobs->
 T.Runs(nat*nat)(A.Packet Value)(P.chunkBounds n fine)(packet n parts)(T.initial _ _ jobs)s->T.finished _ _ s=true->
 returned n fine s=(C.run hash base gate ds n fine,J.records Value n fine,E.edges hash base gate ds n parts fine).
Proof.
 intros Jobs Trace Finished;unfold returned.
 rewrite(SourceDependencyFineCompleted.all _ _ _ _ jobs s Jobs Trace Finished);apply projections.
Qed.
Theorem source jobs s:
 T.Runs(nat*nat)(A.Packet Value)(P.chunkBounds(length ds)(J.fineParts jobs))(packet(length ds)(J.parts jobs))
 (T.initial _ _ (J.parts jobs))s->T.finished _ _ s=true->
 returned(length ds)(J.fineParts jobs)s=
 (SourceSchedulerCountArray.initial(C.values hash base gate ds(length ds)),
 repeat(V.Free Value)(length ds),E.edges hash base gate ds(length ds)(J.parts jobs)(J.fineParts jobs)).
Proof.
 intros Trace Finished;rewrite(tasks _ _ _ _ s(J.parts_positive jobs)Trace Finished).
 rewrite(C.exact _ _ _ _ _ _ (J.fine_positive jobs)),(J.records_initial Value _ _ (J.fine_positive jobs));reflexivity.
Qed.
End Source.
End SourceDependencyInitializedArrays.
Print Assumptions SourceDependencyInitializedArrays.source.
