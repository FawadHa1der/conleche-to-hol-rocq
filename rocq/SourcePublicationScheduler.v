(** Concurrent publication, release-frame invocation, and cursor/count
    reference operations share one checked transition model. The source
    worker/commit program and ready-result routing are later projections. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePublicationCountJoin SourcePublicationFrameHistory
 SourceReleaseFrameLifecycle SourceInstallPublicationArray SourceInstallPublicationControl
 SourceSchedulerCursorCallsite SourceSchedulerCallsiteState SourceSchedulerLabelledRef SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePublicationScheduler.
Section Payload.
Context(V:Type).
Record State:=mkState{records:list(SourceInstallPublicationControl.State V);slots:list SourceReleaseFrameLifecycle.Slot;counts:SourceSchedulerCursorCallsite.State;publications:list(SourceInstallPublicationArray.Event V)}.
Definition initial rows count:=mkState(SourceInstallPublicationArray.initial V(length rows))(SourceReleaseFrameLifecycle.initial rows)(SourceSchedulerCursorCallsite.initial rows count)[].
Definition Valid rows s:=SourcePublicationFrameHistory.Valid V rows(publications s)(records s)(slots s)(SourceSchedulerCallsiteState.ledger(SourceSchedulerCursorCallsite.scheduler(counts s))) /\
 SourceSchedulerCallsiteState.frames(SourceSchedulerCursorCallsite.scheduler(counts s))=SourceReleaseFrameLifecycle.mirror(slots s).
Definition released s next parent key raw:=SourceSchedulerCursorCallsite.mkState(SourceSchedulerCursorCallsite.walk(counts s))
 (SourceSchedulerCallsiteState.releaseResult(SourceSchedulerCursorCallsite.scheduler(counts s))(SourceReleaseFrameLifecycle.mirror next)parent key raw).
Inductive Step rows n target:State->option(SourceTypedRefProtocol.Event nat nat)->State->Prop:=
 |record_step:forall s key event refs next,SourceInstallPublicationArray.Step V(records s)(key,event)refs->
   SourcePublicationFrameHistory.activate V rows key event(slots s)=Some next->
   Step rows n target s None(mkState refs next(counts s)(publications s++[(key,event)]))
 |cursor_step:forall s event out,SourceSchedulerCursorCallsite.Step n target(counts s)event out->
   SourceSchedulerCallsiteState.frames(SourceSchedulerCursorCallsite.scheduler out)=SourceSchedulerCallsiteState.frames(SourceSchedulerCursorCallsite.scheduler(counts s))->
   SourceSchedulerCallsiteState.ledger(SourceSchedulerCursorCallsite.scheduler out)=SourceSchedulerCallsiteState.ledger(SourceSchedulerCursorCallsite.scheduler(counts s))->
   Step rows n target s event(mkState(records s)(slots s)out(publications s))
 |target_step:forall s owner parent next raw,SourceReleaseFrameLifecycle.issue parent(slots s)=Some(next,target)->
   SourceSchedulerLabelledRef.invoke owner(Some parent)(SourceSchedulerCallsiteState.counter(SourceSchedulerCursorCallsite.scheduler(counts s)))=Some raw->
   Step rows n target s(Some SourceTypedRefProtocol.Silent)(mkState(records s)next(released s next parent target raw)(publications s))
 |other_step:forall s parent key next,key<>target->SourceReleaseFrameLifecycle.issue parent(slots s)=Some(next,key)->
   Step rows n target s None(mkState(records s)next(released s next parent key(SourceSchedulerCallsiteState.counter(SourceSchedulerCursorCallsite.scheduler(counts s))))(publications s)).
Inductive Runs rows n target:State->list(SourceTypedRefProtocol.Event nat nat)->State->Prop:=
 |done:forall s,Runs rows n target s[]s
 |more:forall s event mid events out,Step rows n target s event mid->Runs rows n target mid events out->
   Runs rows n target s(SourceSchedulerCallsiteState.emit event events)out.
Theorem one rows n target s event out:Valid rows s->Step rows n target s event out->
 Valid rows out /\ SourceSchedulerCursorCallsite.Runs n target(counts s)(SourceSchedulerCallsiteState.emit event[])(counts out).
Proof.
 intros[Before Mirror]Run;destruct Run as[s key ev refs next One Activate|s ev out One SameFrames SameLedger|
 s owner parent next raw Issue Call|s parent key next Different Issue];split.
 - split;cbn[records slots counts publications].
   + eapply SourcePublicationFrameHistory.record;[exact Before|exact One|exact Activate].
   + rewrite(SourcePublicationCountJoin.activation_stutters V rows _ _ _ _ _ _ _ _ Before One Activate);exact Mirror.
 - constructor.
 - split;cbn[records slots counts publications];[rewrite SameLedger;exact Before|rewrite SameFrames;exact Mirror].
 - eapply SourceSchedulerCursorCallsite.more;[exact One|constructor].
 - split;cbn[records slots counts publications released SourceSchedulerCursorCallsite.scheduler SourceSchedulerCallsiteState.releaseResult SourceSchedulerCallsiteState.ledger SourceSchedulerCallsiteState.frames].
   + eapply SourcePublicationFrameHistory.issued;[exact Before|exact Issue].
   + reflexivity.
 - unfold released;eapply SourceSchedulerCursorCallsite.more with(ev:=Some SourceTypedRefProtocol.Silent);[|constructor].
   eapply SourcePublicationCountJoin.target_owner;[exact Mirror|exact Issue|exact Call].
 - split;cbn[records slots counts publications released SourceSchedulerCursorCallsite.scheduler SourceSchedulerCallsiteState.releaseResult SourceSchedulerCallsiteState.ledger SourceSchedulerCallsiteState.frames].
   + eapply SourcePublicationFrameHistory.issued;[exact Before|exact Issue].
   + reflexivity.
 - unfold released;eapply SourceSchedulerCursorCallsite.more with(ev:=None);[|constructor].
   eapply SourcePublicationCountJoin.other;[exact Different|exact Mirror|exact Issue].
Qed.
Lemma cursor_append n target s first mid second out:SourceSchedulerCursorCallsite.Runs n target s first mid->SourceSchedulerCursorCallsite.Runs n target mid second out->
 SourceSchedulerCursorCallsite.Runs n target s(first++second)out.
Proof.
 intro Run;induction Run as[s|s event mid events last One Rest IH];intro Tail;[exact Tail|].
 replace(SourceSchedulerCallsiteState.emit event events++second)with(SourceSchedulerCallsiteState.emit event(events++second))by(destruct event;reflexivity).
 eapply SourceSchedulerCursorCallsite.more;[exact One|apply IH;exact Tail].
Qed.
Theorem projection rows n target s events out:Runs rows n target s events out->Valid rows s->
 Valid rows out /\ SourceSchedulerCursorCallsite.Runs n target(counts s)events(counts out).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before.
 - split;[exact Before|constructor].
 - destruct(one rows n target s event mid Before First)as[Mid One];destruct(IH Mid)as[After Tail].
   split;[exact After|replace(SourceSchedulerCallsiteState.emit event events)with(SourceSchedulerCallsiteState.emit event[]++events)by(destruct event;reflexivity)].
   eapply cursor_append;[exact One|exact Tail].
Qed.
Theorem initialized rows count:Valid rows(initial rows count).
Proof.
 split;[apply SourcePublicationFrameHistory.initialized|cbn[initial counts slots SourceSchedulerCursorCallsite.initial SourceSchedulerCursorCallsite.scheduler SourceSchedulerCallsiteState.initial SourceSchedulerCallsiteState.frames];symmetry;apply SourceReleaseFrameLifecycle.initial_mirror].
Qed.
End Payload.
End SourcePublicationScheduler.
Print Assumptions SourcePublicationScheduler.projection.
