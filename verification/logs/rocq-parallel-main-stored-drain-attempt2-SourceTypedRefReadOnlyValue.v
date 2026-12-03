(** Uncompiled source draft. Reader invocations and actual reference ticks
    preserve the registered value. The no-writer condition is derived at
    registration; the later trace admits fresh readers but no set/modify
    invocation. This is a typed protocol result, not native pointer identity
    or termination of a blocked get. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefSingleWriter.
From ConLeche Require Import SourceTypedRefTickRuns.
From ConLeche Require Import SourceTypedRefGetCall.
From ConLeche Require Import SourceTypedRefSwapCall.
From ConLeche Require Import SourceTypedRefSwapObservers.
From ConLeche Require Import SourceTypedRefThreadFrames.
From ConLeche Require Import SourceTypedRefReplyEvent.
From ConLeche Require Import SourceTypedRefHistoryReply.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefReadOnlyValue.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module W:=SourceTypedRefSingleWriter.
Section Values.
Context(V R:Type).
Definition ReadEvent(value:V)(event:P.Event V R):Prop:=match event with
 |P.Silent=>True|P.Read _ answer=>answer=value|_=>False end.
Inductive Step:P.State V R->P.Event V R->P.State V R->Prop:=
 |call:forall s who out,H.invoke V R who H.Get s=Some out->Step s P.Silent out
 |advance:forall s who out event,P.tick who s=Some(out,event)->Step s event out.
Inductive Runs:P.State V R->list(P.Event V R)->P.State V R->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->
   Runs s(event::events)out.
Theorem erase s events out:Runs s events out->H.Runs V R s events out.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH].
 - constructor.
 - eapply H.more;[destruct First;[eapply H.call|eapply H.advance];eassumption|exact IH].
Qed.
Lemma tick value s who out event:
 P.Good value s->W.Safe V R None s->P.tick who s=Some(out,event)->
 P.Good value out /\ W.Safe V R None out /\ ReadEvent value event.
Proof.
 intros Good Safe Actual.
 pose proof(W.ticked V R None who s out event Safe Actual)as Outcome.
 destruct(P.refinement V R value s who out event Good Actual)as[next[Observed Last]].
 destruct event as[|reader answer|writer old result written|writer old written].
 - cbn[P.Observe]in Observed;subst next;split;[exact Last|split;[exact Outcome|exact I]].
 - cbn[P.Observe]in Observed;destruct Observed as[Answer Next];subst next.
   split;[exact Last|split;[exact Outcome|exact Answer]].
 - cbn[W.Outcome]in Outcome;destruct Outcome as[f[Impossible Rest]];discriminate.
 - exact(False_rect _ Outcome).
Qed.
Theorem one value s event out:Step s event out->P.Good value s->W.Safe V R None s->
 P.Good value out /\ W.Safe V R None out /\ ReadEvent value event.
Proof.
 intro Actual;destruct Actual as[s who out Invoke|s who out event Tick];intros Good Safe.
 - split;[eapply H.invoke_valid;[exact Good|exact Invoke]|split].
   + eapply (W.invoked V R None who H.Get s out);[exact Safe|exact I|exact Invoke].
   + exact I.
 - exact(tick value s who out event Good Safe Tick).
Qed.
Theorem history value s events out:Runs s events out->P.Good value s->W.Safe V R None s->
 P.Good value out /\ W.Safe V R None out /\ Forall(ReadEvent value)events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intros Good Safe.
 - split;[exact Good|split;[exact Safe|constructor]].
 - destruct(one value s event mid First Good Safe)as[Middle[SafeMid Event]].
   destruct(IH Middle SafeMid)as[Last[SafeOut Events]].
   split;[exact Last|split;[exact SafeOut|constructor;assumption]].
Qed.
Lemma ticks s events out:SourceTypedRefTickRuns.Runs V R s events out->
 Runs s(map snd events)out.
Proof.
 intro Run;induction Run as[s|s who event mid events out Tick Rest IH].
 - constructor.
 - cbn[map snd];eapply more;[eapply advance;exact Tick|exact IH].
Qed.
(** Unlike a supplied get-reply value, the result below follows from a
    fresh invocation, the actual release event and the reader-only trace.
    New readers may be invoked while this reader holds or awaits the cell. *)
Theorem fresh_get value who s mid events out answer:
 P.Good value s->W.Safe V R None s->H.invoke V R who H.Get s=Some mid->
 Runs mid events out->P.threads out who=P.Returned(inl answer)->
 answer=value /\ P.Good value out /\ W.Safe V R None out.
Proof.
 intros Good Safe Invoke Actual Reply.
 assert(Middle:P.Good value mid)by(eapply H.invoke_valid;[exact Good|exact Invoke]).
 assert(SafeMid:W.Safe V R None mid)by(eapply (W.invoked V R None who H.Get s mid);[exact Safe|exact I|exact Invoke]).
 destruct(history value mid events out Actual Middle SafeMid)as[Last[SafeOut Events]].
 destruct(SourceTypedRefHistoryReply.history V R mid events out(erase mid events out Actual)who answer Reply)
 as[Before|[event[Member Released]]].
 - rewrite(SourceTypedRefThreadFrames.invoke_owner V R s who H.Get mid Invoke)in Before;discriminate.
 - rewrite Forall_forall in Events;pose proof(Events event Member)as Value.
   destruct Released as[Read|[written Swap]].
   + subst event;split;[exact Value|split;assumption].
   + subst event;contradiction.
Qed.
Theorem get_call value who s events out answer:
 P.Good value s->W.Safe V R None s->SourceTypedRefGetCall.Call V R who s events out answer->
 answer=value /\ P.Good value out /\ W.Safe V R None out.
Proof.
 intros Good Safe[mid[Invoke[Ticks Reply]]].
 eapply fresh_get;[exact Good|exact Safe|exact Invoke|apply ticks;exact Ticks|exact Reply].
Qed.
Theorem available_safe(s:P.State V R):
 (forall who,SourceTypedRefGetCall.Available V R who s)->W.Safe V R None s.
Proof.
 intros Ready who;destruct(Ready who)as[Idle|[answer Returned]];
 unfold W.SafePhase;rewrite Idle||rewrite Returned;exact I.
Qed.
(** A set on the freshly constructed reference derives both the stored
    value invariant and absence of pending writer phases. No replacement
    equality or post-registration invariant is assumed. *)
Theorem swap_initial initial replacement who events out old:
 SourceTypedRefSwapCall.Call V R who replacement(P.initial initial)events out old->
 P.Good replacement out /\ (forall observer,SourceTypedRefGetCall.Available V R observer out).
Proof.
 intro Actual.
 pose proof Actual as Parts;destruct Parts as[mid[Invoke[Ticks[Cell Reply]]]].
 destruct(H.initialized V R initial _ out
 (SourceTypedRefSwapCall.actual V R who replacement(P.initial initial)events out old Actual))
 as[last[Observed Last]].
 assert(Equal:replacement=last)by(unfold P.Good in Last;rewrite Cell in Last;exact(proj1 Last)).
 split;[rewrite Equal;exact Last|intro observer].
 eapply SourceTypedRefSwapObservers.complete;[exact Actual|left;reflexivity].
Qed.
End Values.
End SourceTypedRefReadOnlyValue.
