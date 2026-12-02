(** installTimed separates the runtime protocol actor from the live-array
    display lane. The commit helper's lane is zero when live reporting is
    disabled; this does not identify its thread with worker zero. The body
    relation remains explicit here and must be the actual selected installer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveReferenceWrites SourcePoolLive SourceStats SourceIOEffects SourceParallelInstallTiming.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelInstallActorTiming.
Definition enabled(s:SourceLiveReferenceWrites.State):=0<?length(SourceLiveReferenceWrites.current s).
Inductive Begin actor lane key time:SourceLiveReferenceWrites.State->SourceLiveReferenceWrites.State->Prop:=
 |begin_disabled:forall s,enabled s=false->Begin actor lane key time s s
 |begin_enabled:forall s out,enabled s=true->SourceLiveReferenceWrites.Begin actor lane key time s out->Begin actor lane key time s out.
Inductive End actor lane(active:bool):SourceLiveReferenceWrites.State->SourceLiveReferenceWrites.State->Prop:=
 |end_disabled:forall s,active=false->End actor lane active s s
 |end_enabled:forall s out,active=true->SourceLiveReferenceWrites.Idle actor lane s out->End actor lane active s out.
Definition begun_values(active:bool) lane key time values:=if active then SourcePoolLive.begin lane key time values else values.
Definition ended_values(active:bool) lane values:=if active then SourcePoolLive.idle lane values else values.
Theorem begin_complete actor lane key time values s:
 SourceLiveReferenceWrites.Model values s->SourceLiveReferenceWrites.Ready actor s->exists out,
 Begin actor lane key time s out /\ SourceLiveReferenceWrites.Model(begun_values(enabled s)lane key time values)out /\
 SourceLiveReferenceWrites.Ready actor out /\ enabled out=enabled s.
Proof.
 intros Model Ready;destruct(enabled s)eqn:Enabled.
 - destruct(SourceLiveReferenceWrites.begin_complete actor lane key time values s Model Ready)as(out & Run & After & Free).
   exists out;split;[apply begin_enabled;assumption|split;[exact After|split;[exact Free|]]].
   unfold enabled;rewrite(proj1(SourceLiveReferenceWrites.begin_size actor lane key time s out Run));exact Enabled.
 - exists s;split;[apply begin_disabled;exact Enabled|split;[exact Model|split;[exact Ready|exact Enabled]]].
Qed.
Theorem end_complete actor lane active values s:
 SourceLiveReferenceWrites.Model values s->SourceLiveReferenceWrites.Ready actor s->exists out,
 End actor lane active s out /\ SourceLiveReferenceWrites.Model(ended_values active lane values)out /\ SourceLiveReferenceWrites.Ready actor out.
Proof.
 intros Model Ready;destruct active.
 - destruct(SourceLiveReferenceWrites.idle_complete actor lane values s Model Ready)as(out & Run & After & Free).
   exists out;split;[apply end_enabled;[reflexivity|exact Run]|split;assumption].
 - exists s;split;[apply end_disabled;reflexivity|split;assumption].
Qed.
Section Body.
Context(X A:Type).
Variable body:nat->nat->X->X->A->option nat->Prop.
Inductive Phase:=Start|Starting(ts:nat)|Installing(ts:nat)(active:bool)|Stopping(ts:nat)(active:bool)(packet:A)(next:option nat)
 |Idling(ts te:nat)(active:bool)(packet:A)(next:option nat)|Done(packet:A)(next:option nat).
Record State:=mkState{shared:X;live:SourceLiveReferenceWrites.State;stats:SourceStats.WStats;phase:Phase}.
Inductive Event:=ClockRead(now:nat)|LiveBegin|InstallBody|LiveIdle.
Inductive Step actor lane key:State->Event->State->Prop:=
 |start:forall s ts,phase s=Start->SourceParallelInstallTiming.Clock ts->Step actor lane key s(ClockRead ts)(mkState(shared s)(live s)(stats s)(Starting ts))
 |begin:forall s ts out,phase s=Starting ts->Begin actor lane key ts(live s)out->Step actor lane key s LiveBegin(mkState(shared s)out(stats s)(Installing ts(enabled(live s))))
 |install:forall s ts active out packet next,phase s=Installing ts active->body actor key(shared s)out packet next->Step actor lane key s InstallBody(mkState out(live s)(stats s)(Stopping ts active packet next))
 |stop:forall s ts te active packet next,phase s=Stopping ts active packet next->SourceParallelInstallTiming.Clock te->Step actor lane key s(ClockRead te)(mkState(shared s)(live s)(stats s)(Idling ts te active packet next))
 |idle:forall s ts te active packet next out,phase s=Idling ts te active packet next->End actor lane active(live s)out->Step actor lane key s LiveIdle(mkState(shared s)out(SourceStats.add(stats s)key ts te)(Done packet next)).
Inductive Runs actor lane key:State->list Event->State->Prop:=
 |refl:forall s,Runs actor lane key s[]s
 |more:forall s event mid events out,Step actor lane key s event mid->Runs actor lane key mid events out->Runs actor lane key s(event::events)out.
Theorem complete actor lane key before after packet next timing values liveBefore ts te:
 body actor key before after packet next->SourceLiveReferenceWrites.Model values liveBefore->SourceLiveReferenceWrites.Ready actor liveBefore->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->exists liveAfter,
 Runs actor lane key(mkState before liveBefore timing Start)
 [ClockRead ts;LiveBegin;InstallBody;ClockRead te;LiveIdle]
 (mkState after liveAfter(SourceStats.add timing key ts te)(Done packet next)) /\
 SourceLiveReferenceWrites.Model(ended_values(enabled liveBefore)lane(begun_values(enabled liveBefore)lane key ts values))liveAfter /\ SourceLiveReferenceWrites.Ready actor liveAfter.
Proof.
 intros Body Model Ready BeforeClock AfterClock.
 destruct(begin_complete actor lane key ts values liveBefore Model Ready)as(started & BeginRun & Begun & Available & Enabled).
 destruct(end_complete actor lane(enabled liveBefore)_ started Begun Available)as(ended & EndRun & Last & FinalReady).
 exists ended;split;[|split;assumption].
 eapply more;[eapply start;[reflexivity|exact BeforeClock]|].
 eapply more;[eapply begin;[reflexivity|exact BeginRun]|].
 eapply more;[eapply install;[reflexivity|exact Body]|].
 eapply more;[eapply stop;[reflexivity|exact AfterClock]|].
 eapply more;[eapply idle;[reflexivity|exact EndRun]|constructor].
Qed.
End Body.
End SourceParallelInstallActorTiming.
