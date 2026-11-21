(** The call-site cursor entitlement follows from actual overlapping
    cursor calls and worker-local increments. The target decrement is
    invoked when its local record is consumed; no cursor-freshness guard
    is imposed on this combined transition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerCursorCalls
 SourceSchedulerLocalCursor SourceSchedulerCallsiteState SourceSchedulerLabelledRef.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorCallsite.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerCursorCalls.
Module L:=SourceSchedulerLabelledRef.
Module W:=SourceSchedulerLocalCursor.
Module S:=SourceSchedulerCallsiteState.
Record State:=mkState{walk:W.State;scheduler:S.State}.
Definition initial rows count:=mkState W.initial(S.initial rows count).
Definition afterConsume s local raw:=mkState local(S.mkState raw(S.frames(scheduler s))(S.ledger(scheduler s))true).
Definition Valid n target s:=W.Valid n(walk s) /\
 (S.cursor(scheduler s)=true<->In target(W.used(walk s))).
Inductive Step n target:State->option(P.Event nat nat)->State->Prop:=
 |claim:forall s owner raw,H.invoke nat nat owner(H.ModifyGet(C.claim n))(W.reference(walk s))=Some raw->
   Step n target s None(mkState(W.invoked(walk s)raw)(scheduler s))
 |cursor_tick:forall s owner raw ev,P.tick owner(W.reference(walk s))=Some(raw,ev)->
   Step n target s None(mkState(W.ticked(walk s)raw ev)(scheduler s))
 |consume_target:forall s owner local raw,W.consume owner(walk s)=Some(local,target)->
   L.invoke owner(Some target)(S.counter(scheduler s))=Some raw->
   Step n target s(Some P.Silent)(afterConsume s local raw)
 |consume_other:forall s owner local key,key<>target->W.consume owner(walk s)=Some(local,key)->
   Step n target s None(mkState local(scheduler s))
 |skip:forall s owner,snd(W.blocks(walk s)owner)<=fst(W.blocks(walk s)owner)->
   Step n target s None(mkState(W.skip owner(walk s))(scheduler s))
 |scheduler_step:forall s ev next,S.Step target(scheduler s)ev next->
   S.cursor next=S.cursor(scheduler s)->Step n target s ev(mkState(walk s)next).
Inductive Runs n target:State->list(P.Event nat nat)->State->Prop:=
 |done:forall s,Runs n target s[]s
 |more:forall s ev mid events out,Step n target s ev mid->Runs n target mid events out->
   Runs n target s(S.emit ev events)out.
Lemma tick_used s raw ev:W.used(W.ticked s raw ev)=W.used s.
Proof. destruct ev;reflexivity. Qed.
Lemma skip_used s owner:W.used(W.skip owner s)=W.used s.
Proof. unfold W.skip;destruct(W.blocks s owner);reflexivity. Qed.
Theorem one n target s ev out:Valid n target s->Step n target s ev out->
 Valid n target out /\ S.Runs target(scheduler s)(S.emit ev[])(scheduler out).
Proof.
 intros[Before Link]Run;destruct Run as[s owner raw Call|s owner raw event Tick|s owner local raw Take Call|
 s owner local key Different Take|s owner Empty|s event next Actual Same];
 cbn[afterConsume walk scheduler S.emit S.cursor];split.
 - split;[eapply W.called;[exact Before|exact Call]|exact Link].
 - constructor.
 - split;[eapply W.tick;[exact Before|exact Tick]|cbn[walk scheduler];rewrite tick_used;exact Link].
 - constructor.
 - destruct(W.taken n(walk s)owner local target Before Take)as[After[Inside[Fresh Used]]].
   split;[exact After|cbn[afterConsume walk scheduler S.cursor];rewrite Used;cbn[In];intuition].
 - assert(Unused:S.cursor(scheduler s)=false).
   {destruct(S.cursor(scheduler s))eqn:Value;[|reflexivity].
    destruct(W.taken n(walk s)owner local target Before Take)as[_[_[Fresh _]]].
    exfalso;apply Fresh;apply(proj1 Link);reflexivity. }
   eapply S.more with(event:=Some P.Silent);[eapply S.cursor_call;[exact Unused|exact Call]|constructor].
 - destruct(W.taken n(walk s)owner local key Before Take)as[After[Inside[Fresh Used]]].
   split;[exact After|cbn[afterConsume walk scheduler S.cursor];rewrite Used;cbn[In];rewrite Link;intuition congruence].
 - constructor.
 - split;[eapply W.skipped;[exact Before|exact Empty]|cbn[walk scheduler];rewrite skip_used;exact Link].
 - constructor.
 - split;[exact Before|cbn[walk scheduler];rewrite Same;exact Link].
 - eapply S.more;[exact Actual|constructor].
Qed.
Lemma scheduler_append target s first mid second out:S.Runs target s first mid->S.Runs target mid second out->
 S.Runs target s(first++second)out.
Proof.
 intro Run;induction Run as[s|s event mid events last One Rest IH];intro Tail;[exact Tail|].
 replace(S.emit event events++second)with(S.emit event(events++second))by(destruct event;reflexivity).
 eapply S.more;[exact One|apply IH;exact Tail].
Qed.
Theorem projection n target s events out:Runs n target s events out->Valid n target s->
 Valid n target out /\ S.Runs target(scheduler s)events(scheduler out).
Proof.
 intro Run;induction Run as[s|s ev mid events out First Rest IH];intro Before.
 - split;[exact Before|constructor].
 - destruct(one n target s ev mid Before First)as[Mid One];destruct(IH Mid)as[After Tail].
   split;[exact After|].
   replace(S.emit ev events)with(S.emit ev[]++events)by(destruct ev;reflexivity).
   eapply scheduler_append;[exact One|exact Tail].
Qed.
Theorem initialized n target rows count:Valid n target(initial rows count).
Proof. split;[apply W.initialized|cbn[initial walk scheduler S.initial S.cursor W.initial W.used In];intuition discriminate]. Qed.
End SourceSchedulerCursorCallsite.
Print Assumptions SourceSchedulerCursorCallsite.projection.
