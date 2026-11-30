(** Worker source phases and actual record-call control share one state.
    tryTake may start only at Take, publication only at Install, and the
    Taken branch uses the real returned bool. Other callers and arbitrary
    ticks are allowed. A NextReady worker therefore has no pending record
    call and all its record references are available. This is the record
    projection; the complete queue/promise/timing interpreter must supply
    the remaining source effects of its control events. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerWorkerControl SourceSchedulerNextReadyControl SourceInstallCallerControl
 SourceInstallInvocationTrace SourceInstallPublicationControl SourceInstallPublicationArray SourceTypedRefProtocol
 SourceSchedulerQueueActorRecordReady ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerWorkerRecordControl.
Section Program.
Context(T V:Type)(workers:nat->bool)(n:nat).
Definition replace(controls:nat->SourceSchedulerWorkerControl.State T)who next:=fun observer=>if observer=?who then next else controls observer.
Lemma same controls who next:replace controls who next who=next.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other controls who next observer:observer<>who->replace controls who next observer=controls observer.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Record State:=mkState{controls:nat->SourceSchedulerWorkerControl.State T;calls:SourceInstallCallerControl.State V}.
Definition Busy s:=forall who key,workers who=true->SourceInstallCallerControl.pending V(calls s)who=Some key->
 SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Take key \/
 SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Install key.
Definition Valid s:=SourceInstallCallerControl.Valid V(calls s) /\ Busy s.
Definition initial controls:=mkState controls(SourceInstallCallerControl.initial V n).
Theorem initialized controls:Valid(initial controls).
Proof. split;[apply SourceInstallCallerControl.initialized|intros who key Worker Pending;discriminate]. Qed.
Definition called s who key out:=mkState(controls s)(SourceInstallCallerControl.mkState V out(SourceInstallCallerControl.replace(SourceInstallCallerControl.pending V(calls s))who(Some key))).
Definition returned s who next:=mkState(replace(controls s)who next)(SourceInstallCallerControl.mkState V(SourceInstallCallerControl.refs V(calls s))(SourceInstallCallerControl.replace(SourceInstallCallerControl.pending V(calls s))who None)).
Definition advanced s who next:=mkState(replace(controls s)who next)(calls s).
Definition ticked s out:=mkState(controls s)(SourceInstallCallerControl.mkState V out(SourceInstallCallerControl.pending V(calls s))).
Definition ordinary(event:SourceSchedulerWorkerControl.Event T):=match event with SourceSchedulerWorkerControl.Taken _ _=>False|_=>True end.
Lemma busy_called s who key out:Busy s->
 (workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Take key \/ SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Install key)->Busy(called s who key out).
Proof.
 intros Before At observer index Worker Pending;cbn[called calls SourceInstallCallerControl.pending]in Pending.
 destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;rewrite SourceInstallCallerControl.same in Pending;injection Pending as Equal;subst index;apply At;exact Worker.
 - rewrite SourceInstallCallerControl.other in Pending by exact Different;apply(Before observer index Worker Pending).
Qed.
Lemma busy_returned s who next:Busy s->Busy(returned s who next).
Proof.
 intros Before observer key Worker Pending;cbn[returned calls SourceInstallCallerControl.pending]in Pending.
 destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;rewrite SourceInstallCallerControl.same in Pending;discriminate.
 - rewrite SourceInstallCallerControl.other in Pending by exact Different.
   cbn[returned controls];rewrite other by exact Different;apply(Before observer key Worker Pending).
Qed.
Lemma busy_advanced s who next:Busy s->SourceInstallCallerControl.pending V(calls s)who=None->Busy(advanced s who next).
Proof.
 intros Before Free observer key Worker Pending;cbn[advanced calls]in Pending.
 destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;rewrite Free in Pending;discriminate.
 - cbn[advanced controls];rewrite other by exact Different;apply(Before observer key Worker Pending).
Qed.
Inductive Step:State->State->Prop:=
 |claim:forall s who key before after,workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Take key->
   SourceInstallCallerControl.pending V(calls s)who=None->nth_error(SourceInstallCallerControl.refs V(calls s))key=Some before->
   SourceInstallPublicationControl.take V who before=Some after->
   Step s(called s who key(ExportRoundsSet.set(SourceInstallPublicationControl.State V)(SourceInstallCallerControl.refs V(calls s))key after))
 |publish:forall s who key before after value,workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Install key->
   SourceInstallCallerControl.pending V(calls s)who=None->nth_error(SourceInstallCallerControl.refs V(calls s))key=Some before->
   SourceInstallPublicationControl.publish V who value before=Some after->
   Step s(called s who key(ExportRoundsSet.set(SourceInstallPublicationControl.State V)(SourceInstallCallerControl.refs V(calls s))key after))
 |environment:forall s who key event out,workers who=false->SourceInstallCallerControl.pending V(calls s)who=None->
   SourceInstallInvocationTrace.Step V(SourceInstallCallerControl.refs V(calls s))[who](key,event)out->Step s(called s who key out)
 |physical:forall s key event out,SourceInstallInvocationTrace.Step V(SourceInstallCallerControl.refs V(calls s))[](key,event)out->Step s(ticked s out)
 |taken:forall s who key cell answer next,workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Take key->
   SourceInstallCallerControl.pending V(calls s)who=Some key->nth_error(SourceInstallCallerControl.refs V(calls s))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)who=SourceTypedRefProtocol.Returned(inr answer)->
   SourceSchedulerWorkerControl.advance T n(controls s who)(SourceSchedulerWorkerControl.Taken T answer)=Some next->Step s(returned s who next)
 |stored:forall s who key cell old,workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Install key->
   SourceInstallCallerControl.pending V(calls s)who=Some key->nth_error(SourceInstallCallerControl.refs V(calls s))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)who=SourceTypedRefProtocol.Returned(inl old)->Step s(returned s who(controls s who))
 |environment_return:forall s who key cell reply,workers who=false->SourceInstallCallerControl.pending V(calls s)who=Some key->
   nth_error(SourceInstallCallerControl.refs V(calls s))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)who=SourceTypedRefProtocol.Returned reply->Step s(returned s who(controls s who))
 |missing:forall s who key next,workers who=true->SourceSchedulerWorkerControl.phase T(controls s who)=SourceSchedulerWorkerControl.Take key->
   SourceInstallCallerControl.pending V(calls s)who=None->nth_error(SourceInstallCallerControl.refs V(calls s))key=None->
   SourceSchedulerWorkerControl.advance T n(controls s who)(SourceSchedulerWorkerControl.Taken T false)=Some next->Step s(advanced s who next)
 |control:forall s who event next,workers who=true->SourceInstallCallerControl.pending V(calls s)who=None->ordinary event->
   SourceSchedulerWorkerControl.advance T n(controls s who)event=Some next->Step s(advanced s who next).
Theorem one s out:Step s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s who key before after Worker At Free Lookup Call|s who key before after value Worker At Free Lookup Call|
 s who key event out Environment Free Actual|s key event out Actual|s who key cell answer next Worker At Pending Lookup Reply Control|
 s who key cell old Worker At Pending Lookup Reply|s who key cell reply Environment Pending Lookup Reply|
 s who key next Worker At Free Missing Control|s who event next Worker Free Ordinary Control];intros[Before Aligned];split.
 - eapply SourceInstallCallerControl.invoked;[exact Before|exact Free|eapply SourceInstallInvocationTrace.indexed;[exact Lookup|apply SourceInstallInvocationTrace.take;exact Call]].
 - apply busy_called;[exact Aligned|intro;left;exact At].
 - eapply SourceInstallCallerControl.invoked;[exact Before|exact Free|eapply SourceInstallInvocationTrace.indexed;[exact Lookup|eapply SourceInstallInvocationTrace.publish;exact Call]].
 - apply busy_called;[exact Aligned|intro;right;exact At].
 - eapply SourceInstallCallerControl.invoked;[exact Before|exact Free|exact Actual].
 - apply busy_called;[exact Aligned|intro Worker;rewrite Environment in Worker;discriminate].
 - eapply SourceInstallCallerControl.one;[eapply SourceInstallCallerControl.tick;exact Actual|exact Before].
 - exact Aligned.
 - eapply SourceInstallCallerControl.one;[eapply SourceInstallCallerControl.returned;[exact Pending|exact Lookup|exact Reply]|exact Before].
 - apply busy_returned;exact Aligned.
 - eapply SourceInstallCallerControl.one;[eapply SourceInstallCallerControl.returned;[exact Pending|exact Lookup|exact Reply]|exact Before].
 - apply busy_returned;exact Aligned.
 - eapply SourceInstallCallerControl.one;[eapply SourceInstallCallerControl.returned;[exact Pending|exact Lookup|exact Reply]|exact Before].
 - apply busy_returned;exact Aligned.
 - exact Before.
 - apply busy_advanced;assumption.
 - exact Before.
 - apply busy_advanced;assumption.
Qed.
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history s out:Runs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem next_ready initialControls out who next:Runs(initial initialControls)out->workers who=true->
 SourceSchedulerWorkerControl.phase T(controls out who)=SourceSchedulerWorkerControl.NextReady next->
 SourceInstallCallerControl.pending V(calls out)who=None /\ SourceSchedulerQueueActorRecordReady.ArrayReady V who(SourceInstallCallerControl.refs V(calls out)).
Proof.
 intros Run Worker Phase;destruct(history _ _ Run(initialized initialControls))as[Good Aligned].
 assert(Free:SourceInstallCallerControl.pending V(calls out)who=None).
 { destruct(SourceInstallCallerControl.pending V(calls out)who)as[key|]eqn:Pending;[|reflexivity].
   destruct(Aligned who key Worker Pending)as[At|At];rewrite Phase in At;discriminate. }
 split;[exact Free|intros key cell At;apply(Good who key cell At);rewrite Free;discriminate].
Qed.
End Program.
End SourceSchedulerWorkerRecordControl.
Print Assumptions SourceSchedulerWorkerRecordControl.next_ready.
