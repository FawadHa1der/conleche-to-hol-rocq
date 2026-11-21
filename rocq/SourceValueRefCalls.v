(** Computed source get and set calls with exact values. Set uses the
    occupied-cell swap path and discards its previous-value reply. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAtomic.
Unset Implicit Arguments.
Module SourceValueRefCalls.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceTypedRefAtomic.
Section Value.
Context(A:Type).
Definition Ref:=P.State A unit.
Definition Ready value(s:Ref):=P.Good value s /\ P.cell s=Some value /\ C.AllQuiet A unit s.
Definition get w(s:Ref):option(Ref*A):=match C.run A unit w H.Get s with
 |Some(out,inl value)=>Some(out,value)|_=>None end.
Definition set w value(s:Ref):option Ref:=match C.run A unit w(H.Swap value)s with
 |Some(out,_)=>Some out|None=>None end.
Theorem initial_ready value:Ready value(P.initial value).
Proof. split;[apply P.initial_good|split;[reflexivity|intro;left;reflexivity]]. Qed.
Theorem get_complete w value s:Ready value s->exists out,get w s=Some(out,value) /\ Ready value out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good A unit w H.Get s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold get;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem set_complete w value old s:Ready old s->exists out,set w value s=Some out /\ Ready value out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good A unit w(H.Swap value)s old Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold set;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
End Value.
End SourceValueRefCalls.
Print Assumptions SourceValueRefCalls.get_complete.
Print Assumptions SourceValueRefCalls.set_complete.
