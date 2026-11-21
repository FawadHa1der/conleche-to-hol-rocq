(** Publication preserves the completed-call invariant of every promise.
    This supplies the readiness needed by stopWorkers' resolveAll walk
    even when installation has stopped at its first error. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseAtomic SourcePromiseReady SourcePromiseSlots ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSlotsReady.
Module P:=SourcePromiseProtocol.
Module C:=SourcePromiseAtomic.
Module R:=SourcePromiseReady.
Module S:=SourcePromiseSlots.
Section Payload.
Context(A:Type).
Lemma replace states k value:Forall(R.Ready A)states->R.Ready A value->
 Forall(R.Ready A)(ExportRoundsSet.set(P.State A)states k value).
Proof.
 intros All Valid;revert k;induction All;intro k;destruct k;cbn[ExportRoundsSet.set];constructor;auto.
Qed.
Lemma lookup_ready states k state:Forall(R.Ready A)states->nth_error states k=Some state->R.Ready A state.
Proof. intros All Found;rewrite Forall_forall in All;apply All;apply nth_error_In with(n:=k);exact Found. Qed.
Theorem initial n:Forall(R.Ready A)(repeat(P.initial A)n).
Proof. induction n;cbn[repeat];constructor;[apply R.initial|exact IHn]. Qed.
Theorem publish w k value states out:Forall(R.Ready A)states->
 S.publish A w k value states=Some out->Forall(R.Ready A)out.
Proof.
 intros All;unfold S.publish;destruct(nth_error states k)as[state|]eqn:At.
 - destruct(C.run A w(Some value)state)as[next|]eqn:Call;[|discriminate].
   intro Run;injection Run as Equal;subst out;apply replace;[exact All|].
   apply(R.preserves A w(Some value)state next);[|exact Call].
   exact(lookup_ready states k state All At).
 - intro Run;injection Run as Equal;subst out;exact All.
Qed.
End Payload.
End SourcePromiseSlotsReady.
Print Assumptions SourcePromiseSlotsReady.publish.
