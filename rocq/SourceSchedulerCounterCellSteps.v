(** Executed counter-cell primitives project to both the actual labelled
    reference and the reply mailbox. Invariant preservation follows from
    these executions, including equality of the actual tick events. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerCounterCells SourceSchedulerLabelledRef
 SourceSchedulerReplyMailbox SourceSchedulerReplyMirror SourceSchedulerReplySteps.
Unset Implicit Arguments.
Module SourceSchedulerCounterCellSteps.
Theorem request owner token cell out:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.request owner token cell=Some out->
 SourceSchedulerCounterCells.Valid out /\ SourceSchedulerLabelledRef.invoke owner token(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter out) /\
 SourceSchedulerReplyMailbox.invoke owner(match token with Some _=>true|None=>false end)(SourceSchedulerCounterCells.mailbox cell)=Some(SourceSchedulerCounterCells.mailbox out).
Proof.
 intros Good Run;pose proof Run as Saved;unfold SourceSchedulerCounterCells.request in Run.
 destruct(SourceSchedulerLabelledRef.invoke owner token(SourceSchedulerCounterCells.counter cell))as[next|]eqn:Call;[|discriminate].
 destruct(SourceSchedulerReplyMailbox.invoke owner(match token with Some _=>true|None=>false end)(SourceSchedulerCounterCells.mailbox cell))as[mail|]eqn:Mail;[|discriminate].
 injection Run as Out;subst out;cbn[SourceSchedulerCounterCells.counter SourceSchedulerCounterCells.mailbox];split;[|split;reflexivity||assumption].
 destruct(SourceSchedulerCounterCells.requested owner token cell next Good Call)as[after[Actual[_ Valid]]].
 rewrite Saved in Actual;injection Actual as Equal;subst after;exact Valid.
Qed.
Theorem advance owner cell out event:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.advance owner cell=Some(out,event)->
 SourceSchedulerCounterCells.Valid out /\ SourceSchedulerLabelledRef.advance owner(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter out,event) /\
 SourceSchedulerReplyMailbox.advance owner(SourceSchedulerCounterCells.mailbox cell)=Some(SourceSchedulerCounterCells.mailbox out,event).
Proof.
 intros Good Run;pose proof Run as Saved;unfold SourceSchedulerCounterCells.advance in Run.
 destruct(SourceSchedulerLabelledRef.advance owner(SourceSchedulerCounterCells.counter cell))as[[next ev]|]eqn:Call;[|discriminate].
 destruct(SourceSchedulerReplyMailbox.advance owner(SourceSchedulerCounterCells.mailbox cell))as[[mail mev]|]eqn:Mail;[|discriminate].
 injection Run as Out Event;subst out event;cbn[SourceSchedulerCounterCells.counter SourceSchedulerCounterCells.mailbox].
 destruct(SourceSchedulerReplyMirror.advance(SourceSchedulerCounterCells.counter cell)(SourceSchedulerCounterCells.mailbox cell)owner next ev(proj1 Good)Call)as[expected[Actual Mirror]].
 rewrite Mail in Actual;injection Actual as Equal Event;subst expected mev.
 split;[|split;reflexivity||assumption].
 destruct(SourceSchedulerCounterCells.advanced owner cell next ev Good Call)as[after[ActualNext[_ Valid]]].
 rewrite Saved in ActualNext;injection ActualNext as Equal;subst after;exact Valid.
Qed.
Theorem deliver owner cell out key ready:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.deliver owner cell=Some(out,(key,ready))->
 SourceSchedulerCounterCells.Valid out /\ SourceSchedulerCounterCells.counter out=SourceSchedulerCounterCells.counter cell /\ SourceSchedulerReplyMailbox.take owner(SourceSchedulerCounterCells.mailbox cell)=Some(SourceSchedulerCounterCells.mailbox out,(key,ready)).
Proof.
 intros Good Run;pose proof(SourceSchedulerCounterCells.delivered owner cell out key ready Good Run)as[Valid[Same _]].
 split;[exact Valid|split;[exact Same|]].
 unfold SourceSchedulerCounterCells.deliver in Run;destruct(SourceSchedulerReplyMailbox.take owner(SourceSchedulerCounterCells.mailbox cell))as[[mail receipt]|]eqn:Take;[|discriminate].
 injection Run as Out Receipt;subst out receipt;reflexivity.
Qed.
End SourceSchedulerCounterCellSteps.
Print Assumptions SourceSchedulerCounterCellSteps.advance.
