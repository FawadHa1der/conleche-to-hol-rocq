(** Live.report reads the actual indexed shared references. Missing start
    entries have no reference effect. A present entry uses a complete get
    protocol and retains that call's actual answer, including pending calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLiveReferenceArray SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefHistory ExportRoundsSet.
Unset Implicit Arguments.
Module SourceLiveReferenceReads.
Module A:=SourceLiveReferenceArray.
Inductive Read who index:list A.Ref->list A.Ref->option nat->Prop:=
 |missing:forall refs,nth_error refs index=None->Read who index refs refs None
 |present:forall refs cell events out value,nth_error refs index=Some cell->
 SourceTypedRefGetCall.Call nat unit who cell events out value->
 Read who index refs(ExportRoundsSet.set A.Ref refs index out)(Some value).
Theorem size who index refs out answer:Read who index refs out answer->length out=length refs.
Proof. intro Actual;destruct Actual;[reflexivity|apply ExportRoundsSet.size]. Qed.
Theorem complete who index values refs:A.Model values refs->A.Ready who refs->exists out answer,
 Read who index refs out answer /\ (exists values,A.Model values out) /\ A.Ready who out.
Proof.
 intros Model Ready;destruct(nth_error refs index)as[cell|]eqn:At.
 - destruct(A.selected values refs Model index cell At)as[value[Value Good]].
   destruct(SourceTypedRefGetCall.complete nat unit who cell value Good(Ready index cell At))
   as(events & out & answer & Call & Bound & Available & last & Last).
   exists(ExportRoundsSet.set A.Ref refs index out),(Some answer);split.
   + eapply present;[exact At|exact Call].
   + split.
     * exists(ExportRoundsSet.set nat values index last);apply A.replaced;assumption.
     * apply A.ready_set;assumption.
 - exists refs,None;split;[apply missing;exact At|split;[eexists;exact Model|exact Ready]].
Qed.
Theorem absent who index refs out:Read who index refs out None->nth_error refs index=None /\ out=refs.
Proof. intro Actual;inversion Actual;subst;split;assumption||reflexivity. Qed.
Theorem preserved who index refs out answer:Read who index refs out answer->forall values,
 A.Model values refs->A.Ready who refs->(exists values,A.Model values out) /\ A.Ready who out.
Proof.
 intro Actual;destruct Actual as[refs Missing|refs cell events out value At Call];intros values Model Ready.
 - split;[exists values;exact Model|exact Ready].
 - destruct(A.selected values refs Model index cell At)as[old[Value Good]].
   destruct(SourceTypedRefHistory.trace nat unit old cell _ out
    (SourceTypedRefGetCall.actual nat unit who cell events out value Call)Good)as[last[Observed Last]].
   assert(Available:SourceTypedRefGetCall.Available nat unit who out).
   { destruct Call as[mid[Invoke[Ticks Returned]]];right;exists(inl value);exact Returned. }
   split.
   + exists(ExportRoundsSet.set nat values index last);apply A.replaced;assumption.
   + apply A.ready_set;assumption.
Qed.
End SourceLiveReferenceReads.
