(** Literal installTimed ordering around an already proved installer body.
    Both timestamps are actual typed clock replies. The live-array guard is
    read once and retained; enabled begin/idle writes execute through real
    shared-reference calls, and statistics use precisely those two replies.
    The installer relation is instantiated separately with the checked body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveReferenceWrites SourcePoolLive SourceStats SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelInstallTiming.
Definition Clock now:=SourceIOEffects.Runs(SourceIOEffects.request SourceIOEffects.MonoNanos)
 [SourceIOEffects.Response SourceIOEffects.MonoNanos(inr now)](SourceIOEffects.Normal now).
Theorem clock_reply now:Clock now.
Proof. constructor;[exact I|constructor]. Qed.
Definition enabled(s:SourceLiveReferenceWrites.State):=0<?length(SourceLiveReferenceWrites.current s).
Inductive Begin who key time:SourceLiveReferenceWrites.State->SourceLiveReferenceWrites.State->Prop:=
 |begin_disabled:forall s,enabled s=false->Begin who key time s s
 |begin_enabled:forall s out,enabled s=true->SourceLiveReferenceWrites.Begin who who key time s out->Begin who key time s out.
Inductive End who(active:bool):SourceLiveReferenceWrites.State->SourceLiveReferenceWrites.State->Prop:=
 |end_disabled:forall s,active=false->End who active s s
 |end_enabled:forall s out,active=true->SourceLiveReferenceWrites.Idle who who s out->End who active s out.
Definition begun_values(active:bool) who key time values:=if active then SourcePoolLive.begin who key time values else values.
Definition ended_values(active:bool) who values:=if active then SourcePoolLive.idle who values else values.
Theorem begin_complete who key time values s:SourceLiveReferenceWrites.Model values s->SourceLiveReferenceWrites.Ready who s->exists out,
 Begin who key time s out /\ SourceLiveReferenceWrites.Model(begun_values(enabled s)who key time values)out /\
 SourceLiveReferenceWrites.Ready who out /\ enabled out=enabled s.
Proof.
 intros Model Ready;destruct(enabled s)eqn:Enabled.
 - destruct(SourceLiveReferenceWrites.begin_complete who who key time values s Model Ready)as(out & Run & After & Free).
   exists out;split;[apply begin_enabled;assumption|split;[exact After|split;[exact Free|]]].
   unfold enabled;rewrite(proj1(SourceLiveReferenceWrites.begin_size who who key time s out Run));exact Enabled.
 - exists s;split;[apply begin_disabled;exact Enabled|split;[exact Model|split;[exact Ready|exact Enabled]]].
Qed.
Theorem end_complete who active values s:SourceLiveReferenceWrites.Model values s->SourceLiveReferenceWrites.Ready who s->exists out,
 End who active s out /\ SourceLiveReferenceWrites.Model(ended_values active who values)out /\ SourceLiveReferenceWrites.Ready who out.
Proof.
 intros Model Ready;destruct active.
 - destruct(SourceLiveReferenceWrites.idle_complete who who values s Model Ready)as(out & Run & After & Free).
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
Inductive Step who key:State->Event->State->Prop:=
 |start:forall s ts,phase s=Start->Clock ts->Step who key s(ClockRead ts)(mkState(shared s)(live s)(stats s)(Starting ts))
 |begin:forall s ts out,phase s=Starting ts->Begin who key ts(live s)out->Step who key s LiveBegin(mkState(shared s)out(stats s)(Installing ts(enabled(live s))))
 |install:forall s ts active out packet next,phase s=Installing ts active->body who key(shared s)out packet next->Step who key s InstallBody(mkState out(live s)(stats s)(Stopping ts active packet next))
 |stop:forall s ts te active packet next,phase s=Stopping ts active packet next->Clock te->Step who key s(ClockRead te)(mkState(shared s)(live s)(stats s)(Idling ts te active packet next))
 |idle:forall s ts te active packet next out,phase s=Idling ts te active packet next->End who active(live s)out->Step who key s LiveIdle(mkState(shared s)out(SourceStats.add(stats s)key ts te)(Done packet next)).
Inductive Runs who key:State->list Event->State->Prop:=
 |refl:forall s,Runs who key s[]s
 |more:forall s event mid events out,Step who key s event mid->Runs who key mid events out->Runs who key s(event::events)out.
Theorem complete who key before after packet next timing values liveBefore ts te:
 body who key before after packet next->SourceLiveReferenceWrites.Model values liveBefore->SourceLiveReferenceWrites.Ready who liveBefore->Clock ts->Clock te->exists liveAfter,
 Runs who key(mkState before liveBefore timing Start)
 [ClockRead ts;LiveBegin;InstallBody;ClockRead te;LiveIdle]
 (mkState after liveAfter(SourceStats.add timing key ts te)(Done packet next)) /\
 SourceLiveReferenceWrites.Model(ended_values(enabled liveBefore)who(begun_values(enabled liveBefore)who key ts values))liveAfter /\ SourceLiveReferenceWrites.Ready who liveAfter.
Proof.
 intros Body Model Ready BeforeClock AfterClock.
 destruct(begin_complete who key ts values liveBefore Model Ready)as(started & BeginRun & Begun & Available & Enabled).
 destruct(end_complete who(enabled liveBefore)_ started Begun Available)as(ended & EndRun & Last & FinalReady).
 exists ended;split;[|split;assumption].
 eapply more;[eapply start;[reflexivity|exact BeforeClock]|].
 eapply more;[eapply begin;[reflexivity|exact BeginRun]|].
 eapply more;[eapply install;[reflexivity|exact Body]|].
 eapply more;[eapply stop;[reflexivity|exact AfterClock]|].
 eapply more;[eapply idle;[reflexivity|exact EndRun]|constructor].
Qed.
End Body.
End SourceParallelInstallTiming.
Print Assumptions SourceParallelInstallTiming.complete.
