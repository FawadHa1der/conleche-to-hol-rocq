(** A freshly invoked source set/swap completes through the actual atomic
    exchange, even if a reader or modifier currently holds the cell.
    The old value is the real exchange reply; the new stored value and
    caller availability are derived from the execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceTypedRefAnySwapProgress SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefSwapFinishControl.
Section Values.
Context(V R:Type).
Definition Call who replacement s events out old:=exists start ready prefix,
 SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.Swap replacement)s=Some start /\
 SourceTypedRefTickRuns.Runs V R start prefix ready /\
 SourceTypedRefProtocol.threads ready who=SourceTypedRefProtocol.WaitingSwap replacement /\
 SourceTypedRefProtocol.tick who ready=Some(out,SourceTypedRefProtocol.Swapped who old replacement) /\
 events=prefix++[(who,SourceTypedRefProtocol.Swapped who old replacement)].
Theorem actual who replacement s events out old:Call who replacement s events out old->
 SourceTypedRefHistory.Runs V R s(SourceTypedRefProtocol.Silent::map snd events)out.
Proof.
 intros(start & ready & prefix & Invoke & Ticks & Pending & Last & Events);subst events.
 eapply SourceTypedRefHistory.more;
 [eapply SourceTypedRefHistory.call;exact Invoke|apply SourceTypedRefGetCall.ticks].
 eapply SourceTypedRefTickRuns.append;[exact Ticks|eapply SourceTypedRefTickRuns.more;[exact Last|constructor]].
Qed.
Theorem returned who replacement s events out old:Call who replacement s events out old->
 SourceTypedRefProtocol.cell out=Some replacement /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl old).
Proof.
 intros(start & ready & prefix & Invoke & Ticks & Pending & Last & Events).
 unfold SourceTypedRefProtocol.tick in Last;rewrite Pending in Last.
 destruct(SourceTypedRefProtocol.cell ready)as[value|];[|discriminate].
 injection Last as Out Value;subst out value;split;[reflexivity|apply SourceTypedRefProtocol.same].
Qed.
Theorem complete who replacement s value:SourceTypedRefProtocol.Good value s->SourceTypedRefGetCall.Available V R who s->exists events out old,
 Call who replacement s events out old /\ length events<=3 /\
 SourceTypedRefGetCall.Available V R who out /\ SourceTypedRefProtocol.Good replacement out.
Proof.
 intros Good Ready.
 set(mid:=SourceTypedRefProtocol.update s who(SourceTypedRefProtocol.WaitingSwap replacement)).
 assert(Invoke:SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.Swap replacement)s=Some mid).
 { unfold SourceTypedRefHistory.invoke;destruct Ready as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 pose proof(SourceTypedRefHistory.invoke_valid V R value s who(SourceTypedRefHistory.Swap replacement)mid Good Invoke)as MidGood.
 assert(Waiting:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.WaitingSwap replacement).
 { unfold mid,SourceTypedRefProtocol.update;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 destruct(SourceTypedRefAnySwapProgress.acquire V R mid who replacement value MidGood Waiting)
 as(prefix & ready & old & Ticks & Bound & Full & Pending).
 set(out:=SourceTypedRefProtocol.mkState(Some replacement)(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads ready)who(SourceTypedRefProtocol.Returned(inl old)))).
 assert(Exchange:SourceTypedRefProtocol.tick who ready=Some(out,SourceTypedRefProtocol.Swapped who old replacement)).
 { unfold SourceTypedRefProtocol.tick;rewrite Pending,Full;reflexivity. }
 assert(Cell:SourceTypedRefProtocol.cell out=Some replacement)by reflexivity.
 assert(Reply:SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl old)).
 { unfold out;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 set(events:=prefix++[(who,SourceTypedRefProtocol.Swapped who old replacement)]).
 assert(Executed:Call who replacement s events out old).
 { exists mid,ready,prefix;split;[exact Invoke|split;[exact Ticks|split;[exact Pending|split;[exact Exchange|reflexivity]]]]. }
 destruct(SourceTypedRefHistory.trace V R value s _ out(actual who replacement s events out old Executed)Good)as(last & Observed & Last).
 assert(Equal:replacement=last)by(unfold SourceTypedRefProtocol.Good in Last;rewrite Cell in Last;exact(proj1 Last)).
 exists events,out,old;split;[exact Executed|split;[unfold events;rewrite length_app;cbn[length];lia|split;[right;eexists;exact Reply|rewrite Equal;exact Last]]].
Qed.
End Values.
End SourceTypedRefSwapFinishControl.
Print Assumptions SourceTypedRefSwapFinishControl.complete.

Print Assumptions SourceTypedRefSwapFinishControl.returned.
