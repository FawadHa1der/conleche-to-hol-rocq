(** Every concrete tick path of a dependency counter lifts to its actual
    shared counter cell, including the total reply instrumentation.
    The resulting delivery carries the actual decrement's boolean reply. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefModifyAcquisition
 SourceTypedRefModifyProgress SourceTypedRefThreadFrames SourceSchedulerLabelledRef SourceSchedulerCounterCells
 SourceSchedulerCounterCellSteps SourceSchedulerReplyMailbox SourceSchedulerBlockOwnership SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCounterTickProgress.
Definition reference cell:=SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell).
Theorem tick cell who raw event:SourceSchedulerCounterCells.Valid cell->
 SourceTypedRefProtocol.tick who(reference cell)=Some(raw,event)->exists out,
 SourceSchedulerCounterCells.advance who cell=Some(out,event) /\ SourceSchedulerCounterCells.Valid out /\ reference out=raw.
Proof.
 intros Valid Tick.
 set(next:=match event with SourceTypedRefProtocol.Modify owner _ _ _=>SourceSchedulerLabelledRef.released(SourceSchedulerCounterCells.counter cell)raw owner|_=>SourceSchedulerLabelledRef.unchanged(SourceSchedulerCounterCells.counter cell)raw end).
 assert(Call:SourceSchedulerLabelledRef.advance who(SourceSchedulerCounterCells.counter cell)=Some(next,event)).
 { unfold SourceSchedulerLabelledRef.advance;change(SourceTypedRefProtocol.tick who(reference cell))with(SourceTypedRefProtocol.tick who(SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell)))in Tick;rewrite Tick;reflexivity. }
 destruct(SourceSchedulerCounterCells.advanced who cell next event Valid Call)as[out[Run[Same Good]]].
 exists out;split;[exact Run|split;[exact Good|unfold reference;rewrite Same;unfold next;destruct event;reflexivity]].
Qed.
Inductive Runs:SourceSchedulerCounterCells.Cell->list(nat*SourceTypedRefProtocol.Event nat nat)->SourceSchedulerCounterCells.Cell->Prop:=
 |done:forall cell,Runs cell[]cell
 |more:forall cell who event mid events out,SourceSchedulerCounterCells.advance who cell=Some(mid,event)->Runs mid events out->Runs cell((who,event)::events)out.
Lemma append cell first mid second out:Runs cell first mid->Runs mid second out->Runs cell(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem ticks raw events last:SourceTypedRefTickRuns.Runs nat nat raw events last->forall cell,
 reference cell=raw->SourceSchedulerCounterCells.Valid cell->exists out,Runs cell events out /\ SourceSchedulerCounterCells.Valid out /\ reference out=last.
Proof.
 intro Run;induction Run as[raw|raw who event mid events last First Rest IH];intros cell Same Valid.
 - exists cell;split;[constructor|split;assumption].
 - assert(Tick:SourceTypedRefProtocol.tick who(reference cell)=Some(mid,event))by(rewrite Same;exact First).
   destruct(tick cell who mid event Valid Tick)as[next[Step[Good Ref]]].
   destruct(IH next Ref Good)as[out[Suffix[After Final]]].
   exists out;split;[eapply more;[exact Step|exact Suffix]|split;assumption].
Qed.
Theorem delivery cell who out old answer value:SourceSchedulerCounterCells.Valid cell->
 SourceSchedulerCounterCells.advance who cell=Some(out,SourceTypedRefProtocol.Modify who old answer value)->exists final,
 SourceSchedulerCounterCells.deliver who out=Some(final,(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox cell)),answer=?0)) /\
 SourceSchedulerCounterCells.Valid final /\ reference final=reference out.
Proof.
 intros Valid Run;destruct(SourceSchedulerCounterCellSteps.advance who cell out(SourceTypedRefProtocol.Modify who old answer value)Valid Run)as[After[Label Mail]].
 unfold SourceSchedulerReplyMailbox.advance in Mail;destruct(SourceTypedRefProtocol.tick who(SourceSchedulerReplyMailbox.reference(SourceSchedulerCounterCells.mailbox cell)))as[[raw event]|]eqn:Tick;[|discriminate].
 injection Mail as Equal Event;subst event.
 destruct(SourceTypedRefThreadFrames.modify_reply nat nat _ _ _ _ _ _ _ Tick)as[Who Reply].
 assert(Take:exists next,SourceSchedulerReplyMailbox.take who(SourceSchedulerCounterCells.mailbox out)=Some(next,(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox cell)),answer=?0))).
 { rewrite<-Equal;unfold SourceSchedulerReplyMailbox.take;cbn[SourceSchedulerReplyMailbox.observed SourceSchedulerReplyMailbox.slots SourceSchedulerReplyMailbox.reference];rewrite SourceSchedulerBlockOwnership.same,Reply.
   assert(Test:(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox cell))<?S(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox cell))))=true)by(apply Nat.ltb_lt;lia).
   rewrite Test;eexists;reflexivity. }
 destruct Take as[mail Take];set(final:=SourceSchedulerCounterCells.mkCell(SourceSchedulerCounterCells.counter out)mail).
 assert(Delivered:SourceSchedulerCounterCells.deliver who out=Some(final,(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox cell)),answer=?0)))by(unfold SourceSchedulerCounterCells.deliver;rewrite Take;reflexivity).
 exists final;split;[exact Delivered|split;[exact(proj1(SourceSchedulerCounterCells.delivered who out final _ _ After Delivered))|reflexivity]].
Qed.
Theorem pending cell who value:SourceSchedulerCounterCells.Valid cell->SourceTypedRefProtocol.Good value(reference cell)->
 SourceTypedRefProtocol.threads(reference cell)who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement->exists prefix actual index final,
 (exists out,Runs cell(prefix++[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who actual(actual-1)(actual-1))])out /\
 SourceSchedulerCounterCells.deliver who out=Some(final,(index,(actual-1)=?0))) /\
 length prefix<=2 /\ SourceSchedulerCounterCells.Valid final /\ SourceTypedRefProtocol.threads(reference final)who=SourceTypedRefProtocol.Returned(inr(actual-1)).
Proof.
 intros Valid Good Waiting.
 destruct(SourceTypedRefModifyAcquisition.available nat nat(reference cell)who SourceSchedulerCountCalls.decrement value Good Waiting)as[prefix[raw[actual[Prefix[Bound[Cell Pending]]]]]].
 destruct(ticks _ _ _ Prefix cell eq_refl Valid)as[mid[Before[MidValid MidRef]]].
 destruct(SourceTypedRefModifyProgress.ticks nat nat raw who SourceSchedulerCountCalls.decrement actual Cell Pending)as[first[last[Acquire[Release Reply]]]].
 assert(First:SourceTypedRefProtocol.tick who(reference mid)=Some(first,SourceTypedRefProtocol.Silent))by(rewrite MidRef;exact Acquire).
 destruct(tick mid who first SourceTypedRefProtocol.Silent MidValid First)as[held[One[HeldValid HeldRef]]].
 assert(Second:SourceTypedRefProtocol.tick who(reference held)=Some(last,SourceTypedRefProtocol.Modify who actual(actual-1)(actual-1)))by(rewrite HeldRef;exact Release).
 destruct(tick held who last(SourceTypedRefProtocol.Modify who actual(actual-1)(actual-1))HeldValid Second)as[out[Two[OutValid OutRef]]].
 destruct(delivery held who out actual(actual-1)(actual-1)HeldValid Two)as[final[Delivered[FinalValid FinalRef]]].
 exists prefix,actual,(length(SourceSchedulerReplyMailbox.answers(SourceSchedulerCounterCells.mailbox held))),final.
 split;[exists out;split;[eapply append;[exact Before|eapply more;[exact One|eapply more;[exact Two|constructor]]]|exact Delivered]|].
 split;[exact Bound|split;[exact FinalValid|rewrite FinalRef,OutRef;exact Reply]].
Qed.
End SourceSchedulerCounterTickProgress.
Print Assumptions SourceSchedulerCounterTickProgress.ticks.
Print Assumptions SourceSchedulerCounterTickProgress.delivery.
Print Assumptions SourceSchedulerCounterTickProgress.pending.
