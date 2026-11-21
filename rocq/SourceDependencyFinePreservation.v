(** The actual fine-task coordinator preserves payload provenance and
    complete prefix coverage through every claim and computation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceDependencyFineTasks SourceDependencyFineClaims
 SourceDependencyFineInvariant SourceDependencyFineCoverage SourceSchedulerCountCalls
 SourceDependencyGroupBounds ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFinePreservation.
Module T:=SourceDependencyFineTasks.
Module C:=SourceDependencyFineClaims.
Module I:=SourceDependencyFineInvariant.
Module V:=SourceDependencyFineCoverage.
Module R:=SourceSchedulerCountCalls.
Section Tasks.
Context(Payload Value:Type)(fine:list Payload)(compute:Payload->Value).
Local Abbreviation W:=(T.Worker Payload Value).
Local Abbreviation Good:=(I.Good Payload Value fine compute).
Local Abbreviation Worker:=(I.Worker Payload Value fine compute).
Local Abbreviation Halted:=(I.Halted Payload Value fine).
Local Abbreviation Coverage:=(I.Coverage Payload Value fine).
Lemma replaced cursor next s w ref replacement:Good cursor s->R.Ready next ref->cursor<=next->
 Worker replacement->Halted next replacement->
 Coverage next(ExportRoundsSet.set W(T.workers Payload Value s)w replacement)->
 Good next(T.replace Payload Value s w ref replacement).
Proof.
 intros[Ready[Workers[Covered HaltedBefore]]]Next Increase Valid Bound CoverageAfter.
 split;[exact Next|split;[|split;[exact CoverageAfter|]]];cbn[T.replace T.workers].
 - apply SourceDependencyGroupBounds.replace;assumption.
 - apply SourceDependencyGroupBounds.replace;[eapply I.halted_monotone;[exact Increase|exact HaltedBefore]|exact Bound].
Qed.
Theorem claim cursor s w out:Good cursor s->T.claim Payload Value fine w s=Some out->Good(S cursor)out.
Proof.
 intros Before Run;pose proof Before as[Ready[Workers[Covered HaltedBefore]]].
 unfold T.claim in Run;destruct(nth_error(T.workers Payload Value s)w)as[worker|]eqn:At;[|discriminate].
 destruct(T.phase Payload Value worker)as[|index item|]eqn:Phase;try discriminate.
 destruct(C.complete w cursor(T.counter Payload Value s)Ready)as[ref[Call Next]].
 rewrite Call in Run;pose proof(I.lookup _ _ _ Workers w worker At)as[Values Held].
 destruct(nth_error fine cursor)as[item|]eqn:Chunk;injection Run as Equal;subst out.
 - eapply replaced;[exact Before|exact Next|lia|apply I.held_worker;assumption| |].
   + intro Impossible;discriminate.
   + apply V.claimed;assumption.
 - eapply replaced;[exact Before|exact Next|lia|apply I.done_worker;exact Values| |].
   + intro Done;apply nth_error_None in Chunk;unfold Halted;lia.
   + apply V.exhausted;[exact Covered|apply nth_error_None;exact Chunk|exact At|exact Phase].
Qed.
Theorem calculated cursor s w out:Good cursor s->T.compute Payload Value compute w s=Some out->Good cursor out.
Proof.
 intros Before Run;pose proof Before as[Ready[Workers[Covered HaltedBefore]]].
 unfold T.compute in Run;destruct(nth_error(T.workers Payload Value s)w)as[worker|]eqn:At;[|discriminate].
 destruct(T.phase Payload Value worker)as[|index item|]eqn:Phase;try discriminate.
 injection Run as Equal;subst out.
 eapply replaced;[exact Before|exact Ready|lia| | |].
 - apply(I.computed_worker Payload Value fine compute worker index item Phase);apply(I.lookup _ _ _ Workers w worker At).
 - intro Impossible;discriminate.
 - exact(V.computed Payload Value fine cursor(T.workers Payload Value s)w worker index item(compute item)Covered At Phase).
Qed.
Theorem step cursor s action out:Good cursor s->T.step Payload Value fine compute action s=Some out->
 exists next,cursor<=next /\ Good next out.
Proof.
 intros Before Run;destruct action;[exists(S cursor);split;[lia|eapply claim;eauto]|exists cursor;split;[lia|eapply calculated;eauto]].
Qed.
Theorem runs s out:T.Runs Payload Value fine compute s out->forall cursor,Good cursor s->exists next,Good next out.
Proof.
 intro Trace;induction Trace as[s|s action mid out First Rest IH];intros cursor Before.
 - exists cursor;exact Before.
 - destruct(step cursor s action mid Before First)as[next[Increase Mid]];apply(IH next Mid).
Qed.
Theorem initialized jobs out:T.Runs Payload Value fine compute(T.initial Payload Value jobs)out->exists cursor,Good cursor out.
Proof. intro Trace;apply(runs _ _ Trace 0);apply I.initial. Qed.
End Tasks.
End SourceDependencyFinePreservation.
Print Assumptions SourceDependencyFinePreservation.initialized.
