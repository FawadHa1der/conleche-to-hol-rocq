(** The actual interleaved publication-array history activates each
    release frame once. A publication activation is a stutter in the
    invocation-index projection; active walks project to its real steps. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationArray SourceInstallPublicationLedger
 SourceInstallPublicationControl SourceTypedRefProtocol SourceReleaseFrameLifecycle
 SourceReleaseFramePreservation SourceSchedulerReleaseLedger SourceSchedulerIssueLedger SourceSchedulerCallsiteState.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePublicationFrameHistory.
Section Payload.
Context(T:Type)(rows:list(list nat)).
Definition Valid events refs slots ledger:=SourceInstallPublicationArray.Runs T(SourceInstallPublicationArray.initial T(length rows))events refs /\
 SourceReleaseFrameLifecycle.Valid rows(rev(SourceInstallPublicationLedger.released T events))slots /\
 SourceSchedulerIssueLedger.Runs(SourceSchedulerReleaseLedger.initial rows)[](SourceReleaseFrameLifecycle.mirror slots)ledger.
Lemma array_append refs first mid second out:SourceInstallPublicationArray.Runs T refs first mid->SourceInstallPublicationArray.Runs T mid second out->
 SourceInstallPublicationArray.Runs T refs(first++second)out.
Proof.
 intro Run;induction Run;intro Tail;[exact Tail|cbn[app];eapply SourceInstallPublicationArray.more;[exact H|apply IHRun;exact Tail]].
Qed.
Lemma released_append first second:SourceInstallPublicationLedger.released T(first++second)=SourceInstallPublicationLedger.released T first++SourceInstallPublicationLedger.released T second.
Proof.
 induction first as[|[key event]rest IH];[reflexivity|].
 destruct event;cbn[app SourceInstallPublicationLedger.released];rewrite IH;reflexivity.
Qed.
Lemma publication_fresh events key owner old next refs out:SourceInstallPublicationArray.Runs T(SourceInstallPublicationArray.initial T(length rows))events refs->
 SourceInstallPublicationArray.Step T refs(key,SourceTypedRefProtocol.Swapped owner old next)out->~In key(rev(SourceInstallPublicationLedger.released T events)).
Proof.
 intros Before One.
 assert(After:SourceInstallPublicationArray.Runs T(SourceInstallPublicationArray.initial T(length rows))(events++[(key,SourceTypedRefProtocol.Swapped owner old next)])out).
 {eapply array_append;[exact Before|eapply SourceInstallPublicationArray.more;[exact One|constructor]]. }
 pose proof(SourceInstallPublicationLedger.unique T _ _ _ After)as Unique;rewrite released_append in Unique.
 apply NoDup_rev in Unique;rewrite rev_app_distr in Unique;cbn[SourceInstallPublicationLedger.released rev app]in Unique.
 inversion Unique;assumption.
Qed.
Definition activate key(event:SourceTypedRefProtocol.Event(SourceInstallPublicationControl.R.RecordState T)bool)slots:=match event with
 |SourceTypedRefProtocol.Swapped _ _ _=>SourceReleaseFrameLifecycle.activate rows key slots|_=>Some slots end.
Theorem record events refs slots ledger key event next out:Valid events refs slots ledger->
 SourceInstallPublicationArray.Step T refs(key,event)next->activate key event slots=Some out->
 Valid(events++[(key,event)])next out ledger.
Proof.
 intros[Trace[Frames Walk]]One Activated;split.
 - eapply array_append;[exact Trace|eapply SourceInstallPublicationArray.more;[exact One|constructor]].
 - destruct event as[|owner value|owner old answer new|owner old new];cbn[activate]in Activated;
   try(injection Activated as Equal;subst out;rewrite released_append;cbn[SourceInstallPublicationLedger.released];rewrite app_nil_r;split;assumption).
   assert(Fresh:~In key(rev(SourceInstallPublicationLedger.released T events)))by(eapply publication_fresh;[exact Trace|exact One]).
   split.
   + rewrite released_append,rev_app_distr;cbn[SourceInstallPublicationLedger.released rev app];eapply SourceReleaseFramePreservation.activated;[exact Frames|exact Activated].
   + rewrite(SourceReleaseFrameLifecycle.activation_projection rows(rev(SourceInstallPublicationLedger.released T events))slots key out Frames Fresh Activated);exact Walk.
Qed.
Theorem issued events refs slots ledger parent next key:Valid events refs slots ledger->
 SourceReleaseFrameLifecycle.issue parent slots=Some(next,key)->Valid events refs next((parent,key)::ledger).
Proof.
 intros[Trace[Frames Walk]]One;split;[exact Trace|split].
 - eapply SourceReleaseFramePreservation.issued;[exact Frames|exact One].
 - eapply SourceSchedulerCallsiteState.issue_append;[exact Walk|eapply SourceSchedulerIssueLedger.more with(parent:=parent)(key:=key)(next:=SourceReleaseFrameLifecycle.mirror next)].
   + apply SourceReleaseFrameLifecycle.issue_projection;exact One.
   + constructor.
Qed.
Theorem initialized:Valid[](SourceInstallPublicationArray.initial T(length rows))(SourceReleaseFrameLifecycle.initial rows)[].
Proof.
 split;[constructor|split;[apply SourceReleaseFrameLifecycle.initialized|rewrite SourceReleaseFrameLifecycle.initial_mirror;constructor]].
Qed.
End Payload.
End SourcePublicationFrameHistory.
Print Assumptions SourcePublicationFrameHistory.record.
Print Assumptions SourcePublicationFrameHistory.issued.
