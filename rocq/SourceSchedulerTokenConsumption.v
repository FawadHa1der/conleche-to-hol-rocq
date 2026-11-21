(** Executed decrement calls indexed by their scheduler token. Distinct
    source tokens discharge positivity; the callback itself still uses
    the source's saturated subtraction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceSchedulerCountCalls SourceSchedulerDependencyTokens SourceSchedulerTokenRemoval.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerTokenConsumption.
Module C:=SourceSchedulerCountCalls.
Module T:=SourceSchedulerDependencyTokens.
Module R:=SourceSchedulerTokenRemoval.
Fixpoint run owner(tokens:list nat)ref:=match tokens with
 |[]=>Some(ref,[])
 |_::rest=>match C.run owner ref with None=>None|Some(next,ready)=>
   match run owner rest next with None=>None|Some(out,replies)=>Some(out,ready::replies)end end end.
Fixpoint replies count calls:=match calls with 0=>[]|S calls=>((count-1)=?0)::replies(count-1)calls end.
Theorem complete owner tokens:forall pending ref,NoDup pending->NoDup tokens->incl tokens pending->
 C.Ready(length pending)ref->exists out remaining,
 run owner tokens ref=Some(out,replies(length pending)(length tokens)) /\
 C.Ready(length remaining)out /\ R.Pending pending tokens remaining /\
 length pending=length tokens+length remaining.
Proof.
 induction tokens as[|token tail IH];intros pending ref PendingUnique Unique Included Ready.
 - exists ref,pending;split;[reflexivity|split;[exact Ready|split;[apply R.initial;exact PendingUnique|reflexivity]]].
 - inversion Unique as[|h hs Fresh TailUnique];subst h hs.
   destruct(R.available token pending ltac:(apply Included;left;reflexivity))as[next Take].
   pose proof(T.take_distinct token pending PendingUnique next Take)as NextUnique.
   pose proof(T.take_size token pending next Take)as Size.
   assert(TailIncluded:incl tail next).
   {intros x Member;apply(R.contents token pending PendingUnique next Take x);split.
    - intro Equal;subst x;contradiction.
    - apply Included;right;exact Member. }
   destruct(T.last_reply owner pending next token ref Take Ready)as[mid[Step MidReady]].
   destruct(IH next mid NextUnique TailUnique TailIncluded MidReady)as[out[remaining[Rest[Good[Members Length]]]]].
   exists out,remaining;split.
   + cbn[run replies length];rewrite Step,Rest;replace(length pending-1)with(length next)by lia;reflexivity.
   + split;[exact Good|split;[|cbn[length];lia]].
     destruct Members as[RemainingUnique Members];split;[exact RemainingUnique|intro x].
     rewrite Members,(R.contents token pending PendingUnique next Take x);cbn[In];intuition congruence.
Qed.
Theorem reply_at count calls:forall index,index<calls->
 nth_error(replies count calls)index=Some((count-S index)=?0).
Proof.
 revert count;induction calls as[|calls IH];intros count index Inside;[lia|].
 destruct index as[|index];[reflexivity|cbn[replies nth_error];rewrite(IH(count-1)index ltac:(lia))].
 replace(count-1-S index)with(count-S(S index))by lia;reflexivity.
Qed.
Theorem ready_last count calls index:calls<=count->index<calls->
 nth_error(replies count calls)index=Some true<->S index=count.
Proof.
 intros Bound Inside;rewrite(reply_at count calls index Inside);split.
 - intro Read;injection Read as Equal;apply Nat.eqb_eq in Equal;lia.
 - intro Equal;subst count;rewrite Nat.sub_diag;reflexivity.
Qed.
Theorem unique_ready count calls first second:calls<=count->first<calls->second<calls->
 nth_error(replies count calls)first=Some true->nth_error(replies count calls)second=Some true->first=second.
Proof.
 intros Bound First Second FirstRead SecondRead.
 apply(ready_last count calls first Bound First)in FirstRead.
 apply(ready_last count calls second Bound Second)in SecondRead;lia.
Qed.
End SourceSchedulerTokenConsumption.
Print Assumptions SourceSchedulerTokenConsumption.complete.
Print Assumptions SourceSchedulerTokenConsumption.unique_ready.
