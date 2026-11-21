(** Generic ready-reference interface for complete source protocol calls.
    The result type may be a tagged sum when a source reference is used
    by several differently typed modifyGet operations. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAtomic.
Unset Implicit Arguments.
Module SourceTypedRefCalls.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module A:=SourceTypedRefAtomic.
Section Values.
Context(V R:Type).
Definition Ref:=P.State V R.
Definition Ready value(s:Ref):=P.Good value s /\ P.cell s=Some value /\ A.AllQuiet V R s.
Definition get owner(s:Ref):=match A.run V R owner H.Get s with
 |Some(out,inl value)=>Some(out,value)|_=>None end.
Definition modify owner(f:V->R*V)(s:Ref):=match A.run V R owner(H.ModifyGet f)s with
 |Some(out,inr result)=>Some(out,result)|_=>None end.
Theorem initial value:Ready value(P.initial value).
Proof. split;[apply P.initial_good|split;[reflexivity|intro;left;reflexivity]]. Qed.
Theorem get_complete owner value s:Ready value s->exists out,
 get owner s=Some(out,value) /\ Ready value out.
Proof.
 intros[Good[Cell Quiet]];destruct(A.complete_good V R owner H.Get s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[A.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold get;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem modify_complete owner f value s:Ready value s->exists out,
 modify owner f s=Some(out,fst(f value)) /\ Ready(snd(f value))out.
Proof.
 intros[Good[Cell Quiet]];destruct(A.complete_good V R owner(H.ModifyGet f)s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[A.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold modify;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
End Values.
End SourceTypedRefCalls.
Print Assumptions SourceTypedRefCalls.modify_complete.
