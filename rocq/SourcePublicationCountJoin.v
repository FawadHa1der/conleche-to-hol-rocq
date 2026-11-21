(** Publication-created release frames invoke the actual overlapping
    counters. The frame projection commutes with both target and other
    dependency calls, and publication itself preserves that projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePublicationFrameHistory SourceReleaseFrameLifecycle
 SourceInstallPublicationArray SourceInstallPublicationLedger SourceSchedulerCursorCallsite SourceSchedulerCallsiteState
 SourceSchedulerLabelledRef SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePublicationCountJoin.
Theorem activation_stutters(V:Type)rows events refs slots ledger key event next out:
 SourcePublicationFrameHistory.Valid V rows events refs slots ledger->SourceInstallPublicationArray.Step V refs(key,event)next->
 SourcePublicationFrameHistory.activate V rows key event slots=Some out->SourceReleaseFrameLifecycle.mirror out=SourceReleaseFrameLifecycle.mirror slots.
Proof.
 intros[Trace[Frames Walk]]One Activated;destruct event as[|owner value|owner old answer new|owner old new];
 cbn[SourcePublicationFrameHistory.activate]in Activated;try(injection Activated as Equal;subst out;reflexivity).
 apply(SourceReleaseFrameLifecycle.activation_projection rows(rev(SourceInstallPublicationLedger.released V events))slots key out Frames).
 - eapply SourcePublicationFrameHistory.publication_fresh;[exact Trace|exact One].
 - exact Activated.
Qed.
Theorem target_owner n key s slots owner parent next raw:
 SourceSchedulerCallsiteState.frames(SourceSchedulerCursorCallsite.scheduler s)=SourceReleaseFrameLifecycle.mirror slots->SourceReleaseFrameLifecycle.issue parent slots=Some(next,key)->
 SourceSchedulerLabelledRef.invoke owner(Some parent)(SourceSchedulerCallsiteState.counter(SourceSchedulerCursorCallsite.scheduler s))=Some raw->
 SourceSchedulerCursorCallsite.Step n key s(Some SourceTypedRefProtocol.Silent)(SourceSchedulerCursorCallsite.mkState(SourceSchedulerCursorCallsite.walk s)(SourceSchedulerCallsiteState.releaseResult(SourceSchedulerCursorCallsite.scheduler s)(SourceReleaseFrameLifecycle.mirror next)parent key raw)).
Proof.
 intros Mirror Issued Call;eapply SourceSchedulerCursorCallsite.scheduler_step;[|reflexivity].
 eapply SourceSchedulerCallsiteState.release_target with(owner:=owner).
 - rewrite Mirror;apply SourceReleaseFrameLifecycle.issue_projection;exact Issued.
 - exact Call.
Qed.
Theorem other n key s slots parent next value:value<>key->
 SourceSchedulerCallsiteState.frames(SourceSchedulerCursorCallsite.scheduler s)=SourceReleaseFrameLifecycle.mirror slots->SourceReleaseFrameLifecycle.issue parent slots=Some(next,value)->
 SourceSchedulerCursorCallsite.Step n key s None(SourceSchedulerCursorCallsite.mkState(SourceSchedulerCursorCallsite.walk s)(SourceSchedulerCallsiteState.releaseResult(SourceSchedulerCursorCallsite.scheduler s)(SourceReleaseFrameLifecycle.mirror next)parent value(SourceSchedulerCallsiteState.counter(SourceSchedulerCursorCallsite.scheduler s)))).
Proof.
 intros Different Mirror Issued;eapply SourceSchedulerCursorCallsite.scheduler_step;[|reflexivity].
 apply SourceSchedulerCallsiteState.release_other;[exact Different|rewrite Mirror;apply SourceReleaseFrameLifecycle.issue_projection;exact Issued].
Qed.
End SourcePublicationCountJoin.
Print Assumptions SourcePublicationCountJoin.target_owner.
