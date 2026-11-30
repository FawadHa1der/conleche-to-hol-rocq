(** Instrument real record operations with their invoking caller.
    Ticks carry no invocation, including a tick completing another owner.
    An observer absent from the actual invocation trace stays available. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationArray SourceInstallForeignAvailable
 SourceInstallForeignArray SourceSchedulerQueueActorRecordReady SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallInvocationTrace.
Section Payload.
Context(V:Type).
Inductive RefStep:SourceInstallPublicationControl.State V->list nat->SourceTypedRefProtocol.Event(SourceInstallRecordState.SourceInstallRecordState.RecordState V)bool->SourceInstallPublicationControl.State V->Prop:=
 |get:forall s owner out,SourceInstallPublicationControl.get V owner s=Some out->RefStep s[owner]SourceTypedRefProtocol.Silent out
 |take:forall s owner out,SourceInstallPublicationControl.take V owner s=Some out->RefStep s[owner]SourceTypedRefProtocol.Silent out
 |publish:forall s owner value out,SourceInstallPublicationControl.publish V owner value s=Some out->RefStep s[owner]SourceTypedRefProtocol.Silent out
 |tick:forall s owner event out,SourceInstallPublicationControl.advance V owner s=Some(out,event)->RefStep s[]event out.
Theorem ref_project s event out:SourceInstallPublicationControl.Step V s event out->exists calls,RefStep s calls event out.
Proof. intro Run;destruct Run;[exists[owner];apply get|exists[owner];apply take|exists[owner];eapply publish|exists[];eapply tick];eassumption. Qed.
Theorem ref_actual s calls event out:RefStep s calls event out->SourceInstallPublicationControl.Step V s event out.
Proof. intro Run;destruct Run;[eapply SourceInstallPublicationControl.read|eapply SourceInstallPublicationControl.claim|eapply SourceInstallPublicationControl.write|eapply SourceInstallPublicationControl.tick];eassumption. Qed.
Theorem foreign observer s calls event out:RefStep s calls event out->~In observer calls->SourceInstallForeignAvailable.Step V observer s event out.
Proof.
 intro Run;destruct Run;intro Absent.
 - eapply SourceInstallForeignAvailable.read with(owner:=owner);[intro Equal;subst observer;apply Absent;left;reflexivity|exact H].
 - eapply SourceInstallForeignAvailable.claim with(owner:=owner);[intro Equal;subst observer;apply Absent;left;reflexivity|exact H].
 - eapply SourceInstallForeignAvailable.write with(owner:=owner);[intro Equal;subst observer;apply Absent;left;reflexivity|exact H].
 - eapply SourceInstallForeignAvailable.tick;exact H.
Qed.
Inductive Step:list(SourceInstallPublicationControl.State V)->list nat->SourceInstallPublicationArray.Event V->list(SourceInstallPublicationControl.State V)->Prop:=
 |indexed:forall refs key before calls event after,nth_error refs key=Some before->RefStep before calls event after->
   Step refs calls(key,event)(ExportRoundsSet.set(SourceInstallPublicationControl.State V)refs key after).
Theorem project refs event out:SourceInstallPublicationArray.Step V refs event out->exists calls,Step refs calls event out.
Proof.
 intro Run;destruct Run as[refs key before event after At One];destruct(ref_project before event after One)as[calls Trace];exists calls;eapply indexed;[exact At|exact Trace].
Qed.
Theorem actual refs calls event out:Step refs calls event out->SourceInstallPublicationArray.Step V refs event out.
Proof. intro Run;destruct Run;eapply SourceInstallPublicationArray.indexed;[exact H|apply ref_actual with(calls:=calls);exact H0]. Qed.
Theorem available observer refs calls event out:Step refs calls event out->~In observer calls->
 SourceSchedulerQueueActorRecordReady.ArrayReady V observer refs->SourceSchedulerQueueActorRecordReady.ArrayReady V observer out.
Proof.
 intros Run Absent Ready;destruct Run as[refs key before calls event after At One].
 eapply SourceInstallForeignArray.ready;[|exact Ready].
 eapply SourceInstallForeignArray.indexed;[exact At|eapply foreign;[exact One|exact Absent]].
Qed.
Inductive Runs:list(SourceInstallPublicationControl.State V)->list nat->list(SourceInstallPublicationArray.Event V)->list(SourceInstallPublicationControl.State V)->Prop:=
 |done:forall refs,Runs refs[][]refs
 |more:forall refs calls event mid rest events out,Step refs calls event mid->Runs mid rest events out->Runs refs(calls++rest)(event::events)out.
Theorem history refs calls events out:Runs refs calls events out->SourceInstallPublicationArray.Runs V refs events out.
Proof. intro Run;induction Run;[constructor|eapply SourceInstallPublicationArray.more;[eapply actual;exact H|exact IHRun]]. Qed.
Theorem append refs calls events mid rest suffix out:Runs refs calls events mid->Runs mid rest suffix out->Runs refs(calls++rest)(events++suffix)out.
Proof.
 intro Run;induction Run;intro Tail;[exact Tail|cbn[app];rewrite<-app_assoc;eapply more;[exact H|apply IHRun;exact Tail]].
Qed.
Theorem ready observer refs calls events out:Runs refs calls events out->~In observer calls->
 SourceSchedulerQueueActorRecordReady.ArrayReady V observer refs->SourceSchedulerQueueActorRecordReady.ArrayReady V observer out.
Proof.
 intro Run;induction Run;intros Absent Ready;[exact Ready|].
 apply IHRun.
 - intro Inside;apply Absent;apply in_or_app;right;exact Inside.
 - eapply available;[exact H|intro Inside;apply Absent;apply in_or_app;left;exact Inside|exact Ready].
Qed.
End Payload.
End SourceInstallInvocationTrace.
Print Assumptions SourceInstallInvocationTrace.ready.
