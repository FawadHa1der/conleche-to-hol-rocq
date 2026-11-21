(** A pending get has a finite execution from every good reference state.
    It may first finish another reader or a held writer. The returned
    value is the value actually read after that release, not necessarily
    the value at invocation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefGetProgress.
Section Values.
Context(V R:Type).
Theorem occupied s who value:
 SourceTypedRefProtocol.cell s=Some value->SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingGet->exists events out,
 SourceTypedRefTickRuns.Runs V R s events out /\ length events<=3 /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl value).
Proof.
 intros Cell Waiting.
 set(mid:=SourceTypedRefProtocol.mkState None(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)who(SourceTypedRefProtocol.HeldGet value false))).
 assert(First:SourceTypedRefProtocol.tick who s=Some(mid,SourceTypedRefProtocol.Silent))by(unfold SourceTypedRefProtocol.tick;rewrite Waiting,Cell;reflexivity).
 assert(Held:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.HeldGet value false)by(unfold mid;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same).
 destruct(SourceTypedRefTickRuns.reader V R mid who value false Held)as[events[out[Run[Bound[Full[Reply Frame]]]]]].
 exists((who,SourceTypedRefProtocol.Silent)::events),out;split;[eapply SourceTypedRefTickRuns.more;[exact First|exact Run]|split;[cbn;lia|exact Reply]].
Qed.
Theorem release_modify(s:SourceTypedRefProtocol.State V R)who f value:
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.HeldModify f value->exists out,
 SourceTypedRefProtocol.tick who s=Some(out,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value))) /\
 SourceTypedRefProtocol.cell out=Some(snd(f value)) /\
 forall other,other<>who->SourceTypedRefProtocol.threads out other=SourceTypedRefProtocol.threads s other.
Proof.
 intro Held;exists(SourceTypedRefProtocol.mkState(Some(snd(f value)))(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)who(SourceTypedRefProtocol.Returned(inr(fst(f value)))))).
 split;[unfold SourceTypedRefProtocol.tick;rewrite Held;reflexivity|split;[reflexivity|intros other Different;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.other;exact Different]].
Qed.
Theorem complete s who value:SourceTypedRefProtocol.Good value s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingGet->exists events out result,
 SourceTypedRefTickRuns.Runs V R s events out /\ length events<=5 /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl result).
Proof.
 intros Good Waiting;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - destruct(occupied s who stored Cell Waiting)as[events[out[Run[Bound Reply]]]].
   exists events,out,stored;split;[exact Run|split;[lia|exact Reply]].
 - destruct Good as[owner[Own Others]].
   destruct(SourceTypedRefProtocol.threads s owner)as[| |f|held copied|f held|answer|next]eqn:At;cbn[SourceTypedRefProtocol.owned]in Own;try discriminate.
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(SourceTypedRefTickRuns.reader V R s owner value copied At)as[prefix[mid[Read[ReadBound[Full[OldReply Frame]]]]]].
     assert(MidWaiting:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.WaitingGet)by(rewrite Frame by exact Different;exact Waiting).
     destruct(occupied mid who value Full MidWaiting)as[events[out[Run[Bound Reply]]]].
     exists(prefix++events),out,value;split;[eapply SourceTypedRefTickRuns.append;[exact Read|exact Run]|split;[rewrite length_app;lia|exact Reply]].
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(release_modify s owner f value At)as[mid[Write[Full Frame]]].
     assert(MidWaiting:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.WaitingGet)by(rewrite Frame by exact Different;exact Waiting).
     destruct(occupied mid who(snd(f value))Full MidWaiting)as[events[out[Run[Bound Reply]]]].
     exists((owner,SourceTypedRefProtocol.Modify owner value(fst(f value))(snd(f value)))::events),out,(snd(f value)).
     split;[eapply SourceTypedRefTickRuns.more;[exact Write|exact Run]|split;[cbn;lia|exact Reply]].
Qed.
End Values.
End SourceTypedRefGetProgress.
Print Assumptions SourceTypedRefGetProgress.complete.
