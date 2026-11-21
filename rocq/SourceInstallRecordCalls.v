(** Actual record-reference calls: tryTake via modifyGet, set-done via
    swap/discard, and peekDone via get. Complete claim/store/read paths
    are computed from a fresh reference, with exact delivered payloads. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAtomic SourceInstallRecordState.
Unset Implicit Arguments.
Module SourceInstallRecordCalls.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceTypedRefAtomic.
Module S:=SourceInstallRecordState.
Section Payload.
Context(A:Type).
Local Abbreviation R:=(S.RecordState A).
Local Abbreviation Ref:=(P.State R bool).
Definition take w(s:Ref):option(Ref*bool):=match C.run R bool w(H.ModifyGet(S.take A))s with
 |Some(out,inr answer)=>Some(out,answer)|_=>None end.
Definition store w q(s:Ref):option Ref:=match C.run R bool w(H.Swap(S.Done A q))s with
 |Some(out,_)=>Some out|None=>None end.
Definition peek w(s:Ref):option(Ref*option A):=match C.run R bool w H.Get s with
 |Some(out,inl value)=>Some(out,S.peek A value)|_=>None end.
Definition Ready value(s:Ref):=P.Good value s /\ P.cell s=Some value /\ C.AllQuiet R bool s.
Theorem take_complete w value s:Ready value s->exists out,
 take w s=Some(out,fst(S.take A value)) /\ Ready(snd(S.take A value))out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good R bool w(H.ModifyGet(S.take A))s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold take;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem store_complete w q value s:Ready value s->exists out,store w q s=Some out /\ Ready(S.Done A q)out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good R bool w(H.Swap(S.Done A q))s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold store;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem peek_complete w value s:Ready value s->exists out,
 peek w s=Some(out,S.peek A value) /\ Ready value out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good R bool w H.Get s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold peek;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem initial_ready:Ready(S.Free A)(P.initial(S.Free A)).
Proof. split;[apply P.initial_good|split;[reflexivity|intro;left;reflexivity]]. Qed.
Theorem claim_store_read owner commit q:exists taken published read,
 take owner(P.initial(S.Free A))=Some(taken,true) /\
 store owner q taken=Some published /\ peek commit published=Some(read,Some q) /\ Ready(S.Done A q)read.
Proof.
 destruct(take_complete owner(S.Free A)(P.initial(S.Free A))initial_ready)as[taken[Claim Taken]].
 cbn[S.take fst snd]in Claim,Taken.
 destruct(store_complete owner q(S.Taken A)taken Taken)as[published[Stored ReadyPublished]].
 destruct(peek_complete commit(S.Done A q)published ReadyPublished)as[read[Read ReadyRead]].
 exists taken,published,read;split;[exact Claim|split;[exact Stored|split;[exact Read|exact ReadyRead]]].
Qed.
End Payload.
End SourceInstallRecordCalls.
Print Assumptions SourceInstallRecordCalls.claim_store_read.
