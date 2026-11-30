(** A returned get/swap value in a tick-only history either predates the
    history or occurs in its actual read/swap release event. A fresh get
    invocation rules out the stale reply case without decidable payloads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefThreadFrames SourceTypedRefTickRuns SourceTypedRefGetCall SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefReplyEvent.
Module P:=SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Definition Released who value(event:P.Event V R):=event=P.Read who value \/ exists next,event=P.Swapped who value next.
Lemma tick s caller out event who value:P.tick caller s=Some(out,event)->P.threads out who=P.Returned(inl value)->
 P.threads s who=P.Returned(inl value) \/ Released who value event.
Proof.
 intros Tick Reply;destruct(Nat.eq_dec who caller)as[->|Different].
 2:{left;rewrite<-(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different);exact Reply. }
 unfold P.tick in Tick;destruct(P.threads s caller)as[| |f|held copied|f held|answer|next]eqn:Phase;try discriminate.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - destruct copied;injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;injection Reply as Equal;subst held;right;left;reflexivity.
   + unfold P.update in Reply;cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
 - injection Tick as Out Event;subst out event;cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;injection Reply as Equal;subst old;right;right;exists next;reflexivity.
   + rewrite Phase in Reply;discriminate.
Qed.
Theorem history s events out:SourceTypedRefTickRuns.Runs V R s events out->forall who value,
 P.threads out who=P.Returned(inl value)->P.threads s who=P.Returned(inl value) \/ exists event,In event(map snd events) /\ Released who value event.
Proof.
 intro Run;induction Run as[s|s caller event mid events out Tick Rest IH];intros who value Reply.
 - left;exact Reply.
 - destruct(IH who value Reply)as[Middle|[ev[Member Release]]].
   + destruct(tick s caller mid event who value Tick Middle)as[Before|Release].
     * left;exact Before.
     * right;exists event;split;[left;reflexivity|exact Release].
   + right;exists ev;split;[right;exact Member|exact Release].
Qed.
Theorem fresh_get who s events out value:SourceTypedRefGetCall.Call V R who s events out value->
 exists event,In event(map snd events) /\ Released who value event.
Proof.
 intros(mid & Invoke & Ticks & Reply);destruct(history mid events out Ticks who value Reply)as[Before|Release];[|exact Release].
 rewrite(SourceTypedRefThreadFrames.invoke_owner V R s who SourceTypedRefHistory.Get mid Invoke)in Before;discriminate.
Qed.
End Values.
End SourceTypedRefReplyEvent.
Print Assumptions SourceTypedRefReplyEvent.fresh_get.
