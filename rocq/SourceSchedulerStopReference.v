(** The scheduler stop reference has only source get calls and set true.
    All calls may overlap. Actual atomic exchange/reader-release events
    yield a monotone sequential history; retained replies are not confused
    with the value currently stored when a worker later resumes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStopReference.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Definition Ref:=P.State bool unit.
Definition Event:=P.Event bool unit.
Definition Allowed(op:H.Request bool unit):Prop:=match op with H.Get=>True|H.Swap value=>value=true|H.ModifyGet _=>False end.
Definition SafePhase(p:P.Phase bool unit):Prop:=match p with
 |P.WaitingModify _|P.HeldModify _ _=>False|P.WaitingSwap value=>value=true|_=>True end.
Definition Safe(s:Ref):=forall who,SafePhase(P.threads s who).
Definition AllowedEvent(event:Event):Prop:=match event with P.Modify _ _ _ _=>False|P.Swapped _ _ next=>next=true|_=>True end.
Definition TrueRead(event:Event):Prop:=match event with P.Read _ value=>value=true|_=>True end.
Lemma replaced s who phase cell:Safe s->SafePhase phase->Safe(P.mkState cell(P.replace(P.threads s)who phase)).
Proof. intros Before Next other;cbn[P.threads];destruct(Nat.eq_dec other who)as[->|Different];[rewrite P.same;exact Next|rewrite P.other by exact Different;apply Before]. Qed.
Theorem invoked s who op out:Safe s->Allowed op->H.invoke bool unit who op s=Some out->Safe out.
Proof.
 intros Before AllowedCall Run;unfold H.invoke in Run;destruct(P.threads s who);try discriminate;
 injection Run as Out;subst out;unfold P.update;apply replaced;[exact Before|destruct op;exact AllowedCall|exact Before|destruct op;exact AllowedCall].
Qed.
Theorem ticked s who out event:Safe s->P.tick who s=Some(out,event)->Safe out /\ AllowedEvent event.
Proof.
 intros Before Run;pose proof(Before who)as Phase;unfold P.tick in Run;
 destruct(P.threads s who)as[| |f|value copied|f value|answer|next]eqn:At;try discriminate;try contradiction.
 - destruct(P.cell s);injection Run as Out Event;subst out event;split;try exact I;[apply replaced;[exact Before|exact I]|exact Before].
 - destruct copied;injection Run as Out Event;subst out event;split;try exact I;unfold P.update;apply replaced;[exact Before|exact I|exact Before|exact I].
 - destruct(P.cell s);injection Run as Out Event;subst out event;split.
   + apply replaced;[exact Before|exact I].
   + exact Phase.
   + exact Before.
   + exact I.
Qed.
Inductive Step:Ref->Event->Ref->Prop:=
 |call:forall s who op out,Allowed op->H.invoke bool unit who op s=Some out->Step s P.Silent out
 |advance:forall s who out event,P.tick who s=Some(out,event)->Step s event out.
Inductive Runs:Ref->list Event->Ref->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem history s events out:Runs s events out->Safe s->H.Runs bool unit s events out /\ Safe out /\ Forall AllowedEvent events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before.
 - split;[constructor|split;[exact Before|constructor]].
 - assert(One:H.Step bool unit s event mid /\ Safe mid /\ AllowedEvent event).
   { destruct First as[s who op mid Permit Invoke|s who mid event Tick].
     - split;[eapply H.call;exact Invoke|split;[eapply invoked;[exact Before|exact Permit|exact Invoke]|exact I]].
     - split;[eapply H.advance;exact Tick|eapply ticked;[exact Before|exact Tick]]. }
   destruct One as[Actual[Mid AllowedOne]];destruct(IH Mid)as[Tail[After AllowedRest]].
   split;[eapply H.more;[exact Actual|exact Tail]|split;[exact After|constructor;assumption]].
Qed.
Theorem initial_safe:Safe(P.initial false).
Proof. intro who;exact I. Qed.
Theorem initialized events out:Runs(P.initial false)events out->exists value,
 H.Observations bool unit false events value /\ P.Good value out /\ Safe out /\ Forall AllowedEvent events.
Proof.
 intro Run;destruct(history _ _ _ Run initial_safe)as[Actual[After AllowedAll]].
 destruct(H.initialized bool unit false events out Actual)as[value[Observed Good]].
 exists value;repeat split;assumption.
Qed.
Theorem observed_true before events after:H.Observations bool unit before events after->before=true->Forall AllowedEvent events->after=true /\ Forall TrueRead events.
Proof.
 intro Run;induction Run as[value|value event middle events after Observed Tail IH];intros IsTrue Permitted.
 - split;[exact IsTrue|constructor].
 - inversion Permitted as[|head rest AllowedOne AllowedRest];subst head rest.
   assert(MiddleTrue:middle=true /\ TrueRead event).
   { destruct event as[|who read|who old answer next|who old next];cbn[P.Observe AllowedEvent TrueRead]in *.
     - split;[congruence|exact I].
     - destruct Observed;split;congruence.
     - contradiction.
     - destruct Observed;split;[congruence|exact I]. }
   destruct MiddleTrue as[MiddleTrue ReadTrue];destruct(IH MiddleTrue AllowedRest)as[After Reads].
   split;[exact After|constructor;assumption].
Qed.
Theorem after_stop s events out:Runs s events out->Safe s->P.Good true s->P.Good true out /\ Safe out /\ Forall TrueRead events.
Proof.
 intros Run Before Good;destruct(history s events out Run Before)as[Actual[After AllowedAll]].
 destruct(H.trace bool unit true s events out Actual Good)as[value[Observed Last]].
 destruct(observed_true true events value Observed eq_refl AllowedAll)as[Equal Reads];subst value;repeat split;assumption.
Qed.
End SourceSchedulerStopReference.
Print Assumptions SourceSchedulerStopReference.initialized.
Print Assumptions SourceSchedulerStopReference.after_stop.
