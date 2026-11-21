(** A pending sole writer completes even when a reader holds the cell.
    At most two reader ticks release it, followed by the writer's two
    ticks. Other waiting readers need not be globally quiescent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefSingleWriter SourceTypedRefTickRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefReadersProgress.
Section Values.
Context(V R:Type).
Theorem complete s who f value:
 SourceTypedRefProtocol.Good value s->SourceTypedRefSingleWriter.Safe V R(Some(who,f))s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists events out,
 SourceTypedRefTickRuns.Runs V R s events out /\ length events<=4 /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f value))).
Proof.
 intros Good Safe Waiting;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal _];subst stored.
   destruct(SourceTypedRefTickRuns.modify_two V R s who f value Cell Waiting)as[out[Run Reply]].
   exists[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value)))],out.
   split;[exact Run|split;[cbn;lia|exact Reply]].
 - destruct Good as[owner[Own Others]];pose proof(Safe owner)as Permit.
   destruct(SourceTypedRefProtocol.threads s owner)as[| |g|held copied|g held|answer|next]eqn:At;cbn[SourceTypedRefProtocol.owned]in Own;try discriminate.
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(SourceTypedRefTickRuns.reader V R s owner value copied At)as[prefix[mid[Read[Bound[CellMid[ReadReply Frame]]]]]].
     assert(MidWaiting:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.WaitingModify f)by(rewrite Frame by exact Different;exact Waiting).
     destruct(SourceTypedRefTickRuns.modify_two V R mid who f value CellMid MidWaiting)as[out[Write Reply]].
     exists(prefix++[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value)))]),out.
     split;[eapply SourceTypedRefTickRuns.append;[exact Read|exact Write]|split;[rewrite app_length;cbn;lia|exact Reply]].
   + cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;injection Permit as Owner Callback;subst owner;rewrite Waiting in At;discriminate.
Qed.
End Values.
End SourceTypedRefReadersProgress.
Print Assumptions SourceTypedRefReadersProgress.complete.
