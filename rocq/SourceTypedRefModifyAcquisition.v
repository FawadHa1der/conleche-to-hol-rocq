(** A pending modifier can acquire an occupied reference after completing
    its current holder. Unlike the queue's single-writer theorem, this
    permits other pending and held modifiers. The acquired value is the
    actual post-release value, never a presumed invocation-time value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefModifyAcquisition.
Section Values.
Context(V R:Type).
Theorem available s who f value:SourceTypedRefProtocol.Good value s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists events out actual,
 SourceTypedRefTickRuns.Runs V R s events out /\ length events<=2 /\ SourceTypedRefProtocol.cell out=Some actual /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.WaitingModify f.
Proof.
 intros Good Waiting;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - exists [],s,stored;split;[constructor|split;[cbn;lia|split;assumption]].
 - destruct Good as[owner[Own Others]].
   destruct(SourceTypedRefProtocol.threads s owner)as[| |g|held copied|g held|answer|next]eqn:At;cbn[SourceTypedRefProtocol.owned]in Own;try discriminate.
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(SourceTypedRefTickRuns.reader V R s owner value copied At)as[events[out[Run[Bound[Full[Reply Frame]]]]]].
     exists events,out,value;split;[exact Run|split;[exact Bound|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]].
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(SourceTypedRefGetProgress.release_modify V R s owner g value At)as[out[Tick[Full Frame]]].
     exists[(owner,SourceTypedRefProtocol.Modify owner value(fst(g value))(snd(g value)))],out,(snd(g value)).
     split;[eapply SourceTypedRefTickRuns.more;[exact Tick|constructor]|split;[cbn;lia|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]].
Qed.
Theorem complete s who f value:SourceTypedRefProtocol.Good value s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists events out actual,
 SourceTypedRefTickRuns.Runs V R s events out /\ length events<=4 /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f actual))).
Proof.
 intros Good Waiting;destruct(available s who f value Good Waiting)as[prefix[mid[actual[Run[Bound[Cell Pending]]]]]].
 destruct(SourceTypedRefTickRuns.modify_two V R mid who f actual Cell Pending)as[out[Write Reply]].
 exists(prefix++[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who actual(fst(f actual))(snd(f actual)))]),out,actual.
 split;[eapply SourceTypedRefTickRuns.append;[exact Run|exact Write]|split;[rewrite length_app;cbn;lia|exact Reply]].
Qed.
End Values.
End SourceTypedRefModifyAcquisition.
Print Assumptions SourceTypedRefModifyAcquisition.available.
Print Assumptions SourceTypedRefModifyAcquisition.complete.
