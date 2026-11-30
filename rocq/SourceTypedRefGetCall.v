(** A newly invoked get completes from a good shared reference. Other
    pending calls may be present; only a holder is advanced before this
    reader. The returned value is its actual retained read reply. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefGetCall.
Section Values.
Context(V R:Type).
Definition Available who(s:SourceTypedRefProtocol.State V R):=
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.Idle \/ exists answer,SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.Returned answer.
Definition Call who s events out answer:=exists mid,
 SourceTypedRefHistory.invoke V R who SourceTypedRefHistory.Get s=Some mid /\
 SourceTypedRefTickRuns.Runs V R mid events out /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl answer).
Lemma ticks s events out:SourceTypedRefTickRuns.Runs V R s events out->
 SourceTypedRefHistory.Runs V R s(map snd events)out.
Proof.
 intro Run;induction Run;[constructor|cbn[map snd];eapply SourceTypedRefHistory.more;[eapply SourceTypedRefHistory.advance;exact H|exact IHRun]].
Qed.
Theorem actual who s events out answer:Call who s events out answer->
 SourceTypedRefHistory.Runs V R s(SourceTypedRefProtocol.Silent::map snd events)out.
Proof.
 intros(mid & Invoke & Ticks & Reply);eapply SourceTypedRefHistory.more;
 [eapply SourceTypedRefHistory.call;exact Invoke|apply ticks;exact Ticks].
Qed.
Theorem complete who s value:SourceTypedRefProtocol.Good value s->Available who s->exists events out answer,
 Call who s events out answer /\ length events<=5 /\ Available who out /\ exists last,SourceTypedRefProtocol.Good last out.
Proof.
 intros Good Ready.
 set(mid:=SourceTypedRefProtocol.update s who SourceTypedRefProtocol.WaitingGet).
 assert(Invoke:SourceTypedRefHistory.invoke V R who SourceTypedRefHistory.Get s=Some mid).
 { unfold SourceTypedRefHistory.invoke;destruct Ready as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 pose proof(SourceTypedRefHistory.invoke_valid V R value s who SourceTypedRefHistory.Get mid Good Invoke)as MidGood.
 assert(Waiting:SourceTypedRefProtocol.threads mid who=SourceTypedRefProtocol.WaitingGet).
 { unfold mid,SourceTypedRefProtocol.update;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 destruct(SourceTypedRefGetProgress.complete V R mid who value MidGood Waiting)as(events & out & answer & Ticks & Bound & Reply).
 assert(Executed:Call who s events out answer)by(exists mid;split;[exact Invoke|split;assumption]).
 destruct(SourceTypedRefHistory.trace V R value s _ out(actual who s events out answer Executed)Good)as(last & Observed & Last).
 exists events,out,answer;split;[exact Executed|split;[exact Bound|split;[right;eexists;exact Reply|exists last;exact Last]]].
Qed.
End Values.
End SourceTypedRefGetCall.
Print Assumptions SourceTypedRefGetCall.complete.
