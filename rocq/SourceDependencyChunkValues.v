(** depsChunk's simultaneous record loop: fresh count/state values and
    indexed groups advance together. The separately checked projections
    are exactly the values returned by this combined source computation.
    Native reference allocation, identity and marking are not abstracted
    into a claim about their C++ implementation here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceTypedRefProtocol SourceInstallRecordState
 SourceSchedulerCountCalls SourceSchedulerCountArray SourceInstallDependencyCounts
 SourceDependencyGroups SourceDependencyGroupFold SourceDependencyGroupedChunk SourceDependencyBuckets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyChunkValues.
Module P:=SourceTypedRefProtocol.
Module R:=SourceInstallRecordState.
Module D:=SourceInstallDependencyCounts.
Module G:=SourceDependencyGroups.
Module F:=SourceDependencyGroupFold.
Module C:=SourceDependencyGroupedChunk.
Section Source.
Context(A:Type).
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Declaration).
Definition Free:=@P.initial(R.RecordState A)bool(R.Free A).
Record Work:=mkWork{counts:list SourceSchedulerCountCalls.Ref;
 states:list(P.State(R.RecordState A)bool);grouped:G.State}.
Definition initial:=mkWork[][]G.empty.
Definition step s k:=mkWork(counts s++[P.initial(D.value hash base gate ds k)])
 (states s++[Free])(F.run(D.dependencies hash base gate ds k)k(grouped s)).
Definition records keys s:=fold_left step keys s.
Definition run n parts lo hi:=let s:=records(seq lo(hi-lo))initial in
 (counts s,states s,SourceDependencyBuckets.run n parts(G.groups(grouped s))).
Lemma count_projection keys:forall s,counts(records keys s)=
 counts s++map(fun k=>@P.initial nat nat(D.value hash base gate ds k))keys.
Proof.
 induction keys as[|k rest IH];intro s;[cbn[records fold_left map];rewrite app_nil_r;reflexivity|].
 change(counts(records rest(step s k))=counts s++map(fun j=>@P.initial nat nat(D.value hash base gate ds j))(k::rest)).
 rewrite IH;cbn[step counts map];rewrite<-app_assoc;reflexivity.
Qed.
Lemma state_projection keys:forall s,states(records keys s)=states s++repeat Free(length keys).
Proof.
 induction keys as[|k rest IH];intro s;[cbn[records fold_left length repeat];rewrite app_nil_r;reflexivity|].
 change(states(records rest(step s k))=states s++repeat Free(length(k::rest))).
 rewrite IH;cbn[step states length repeat];rewrite<-app_assoc;reflexivity.
Qed.
Lemma group_projection keys:forall s,grouped(records keys s)=C.records hash base gate ds keys(grouped s).
Proof.
 induction keys as[|k rest IH];intro s;[reflexivity|].
 change(grouped(records rest(step s k))=C.records hash base gate ds rest(F.run(D.dependencies hash base gate ds k)k(grouped s))).
 rewrite IH;reflexivity.
Qed.
Theorem exact n parts lo hi:run n parts lo hi=
 (D.refs hash base gate ds lo hi,repeat Free(hi-lo),
 SourceDependencyBuckets.run n parts(G.groups(C.run hash base gate ds lo hi))).
Proof.
 unfold run;rewrite count_projection,state_projection,group_projection,length_seq.
 unfold D.refs,SourceSchedulerCountArray.initial,D.values;rewrite map_map;reflexivity.
Qed.
End Source.
End SourceDependencyChunkValues.
Print Assumptions SourceDependencyChunkValues.exact.
