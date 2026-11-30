(** A sequence of completed deferred reads and actual promise progress
    has one coherent final logical view. Only completed reads enter the
    trace; an unresolved slot cannot produce a missing-value answer.
    Projection of the complete checker evaluator to this trace remains
    a separate obligation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredPromiseLookup
 SourceDeferredPromiseReadStable SourcePromiseArrayHistory SourcePromiseSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredPromiseTrace.
Module L:=SourceDeferredPromiseLookup.
Module A:=SourcePromiseArrayHistory.
Module D:=SourceDeferredBase.
Definition snapshot states:D.Slots:=map(fun state=>match SourcePromiseSlots.read L.Slot L.empty state with
 |Some value=>value|None=>L.empty end)states.
Theorem agrees states:L.Agrees states(snapshot states).
Proof.
 split;[apply length_map|intros key value[state[At Read]]].
 unfold snapshot;rewrite nth_error_map,At;cbn[option_map];rewrite Read;reflexivity.
Qed.
Theorem earlier states out slots:A.Runs L.Slot states out->A.Good L.Slot states->
 L.Agrees out slots->L.Agrees states slots.
Proof.
 intros Run Good[Length Values];destruct(A.history L.Slot states out Run Good)as[Final[Size Saved]].
 split;[congruence|intros key value Read;apply Values;exact(Saved L.empty key value Read)].
Qed.
Inductive Observation:=Constant(below:nat)(name:Name)(answer:option ConstantInfo)
 |Table(below:nat)(name:Name)(answer:option ProjTable).
Definition Observed hash base states event:=match event with
 |Constant below name answer=>L.constant hash base states below name=Some answer
 |Table below name answer=>L.table hash base states below name=Some answer end.
Definition Interpreted hash base slots event:=match event with
 |Constant below name answer=>D.find hash base slots below name=answer
 |Table below name answer=>D.findTable hash base slots below name=answer end.
Inductive Trace hash base:list(SourcePromiseProtocol.SourcePromiseProtocol.State L.Slot)->list Observation->
 list(SourcePromiseProtocol.SourcePromiseProtocol.State L.Slot)->Prop:=
 |done:forall states,Trace hash base states[]states
 |observe:forall states event rest out,Observed hash base states event->Trace hash base states rest out->
   Trace hash base states(event::rest)out
 |advance:forall states mid events out,A.Step L.Slot states mid->Trace hash base mid events out->Trace hash base states events out.
Theorem progress hash base states events out:Trace hash base states events out->A.Runs L.Slot states out.
Proof.
 intro Run;induction Run as[states|states event rest out First Rest IH|states mid events out First Rest IH].
 - apply A.done.
 - exact IH.
 - eapply A.more;[exact First|exact IH].
Qed.
Theorem retained hash base states out event:A.Runs L.Slot states out->A.Good L.Slot states->
 Observed hash base states event->Observed hash base out event.
Proof.
 intros Run Good Read;destruct event;cbn[Observed]in Read|-*;
 [eapply SourceDeferredPromiseReadStable.constant|eapply SourceDeferredPromiseReadStable.table];eassumption.
Qed.
Theorem complete hash base states events out:Trace hash base states events out->A.Good L.Slot states->
 A.Good L.Slot out /\ Forall(Observed hash base out)events /\ Forall(Interpreted hash base(snapshot out))events.
Proof.
 intro Run;induction Run as[states|states event rest out First Rest IH|states mid events out First Rest IH];intro Good.
 - split;[exact Good|split;constructor].
 - destruct(IH Good)as[Final[ObservedRest InterpretedRest]].
   pose proof(retained hash base states out event(progress hash base states rest out Rest)Good First)as Saved.
   split;[exact Final|split;[constructor;assumption|constructor;[|exact InterpretedRest]]].
   destruct event;cbn[Interpreted Observed]in *.
   + eapply L.constant_sound;[apply agrees|exact Saved].
   + eapply L.table_sound;[apply agrees|exact Saved].
 - apply IH;exact(proj1(A.one L.Slot states mid First Good)).
Qed.
End SourceDeferredPromiseTrace.
Print Assumptions SourceDeferredPromiseTrace.complete.
