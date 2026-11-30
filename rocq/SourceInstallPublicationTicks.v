(** Lift actual typed-reference ticks into publication control without
    losing the successful-claim ticket or the final publication event. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefTickRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationTicks.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module T:=SourceTypedRefTickRuns.
Module R:=SourceInstallRecordState.
Section Payload.
Context(A:Type).
Lemma reference_observed s raw event:S.reference A(S.observed A s raw event)=raw.
Proof. destruct event as[|who value|who old answer next|who old next];try reflexivity;destruct answer;reflexivity. Qed.
Theorem actual s who raw event:P.tick who(S.reference A s)=Some(raw,event)->S.Step A s event(S.observed A s raw event).
Proof. intro Tick;apply S.tick with(owner:=who);unfold S.advance;rewrite Tick;reflexivity. Qed.
Theorem lift before events raw:T.Runs(R.RecordState A)bool before events raw->forall s,S.reference A s=before->exists out,
 S.Runs A s(map snd events)out /\ S.reference A out=raw.
Proof.
 intro Run;induction Run as[before|before who event mid events raw Tick Rest IH];intros s Equal.
 - exists s;split;[constructor|exact Equal].
 - set(next:=S.observed A s mid event).
   destruct(IH next(reference_observed s mid event))as[out[Run Final]].
   exists out;split;[cbn[map snd];eapply S.more;[apply actual with(who:=who);rewrite Equal;exact Tick|exact Run]|exact Final].
Qed.
Theorem valid s events out:S.Runs A s events out->S.Valid A s->S.Valid A out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply SourceInstallPublicationPreservation.step;eassumption]. Qed.
Theorem append s first mid second out:S.Runs A s first mid->S.Runs A mid second out->S.Runs A s(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply S.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem last s prefix event out:S.Runs A s(prefix++[event])out->exists mid,S.Step A mid event out.
Proof.
 revert s;induction prefix as[|head prefix IH];intros s Run;cbn in Run.
 - inversion Run as[|start ev mid rest final First Tail];subst;inversion Tail;subst;eexists;exact First.
 - inversion Run as[|start ev mid rest final First Tail];subst;apply(IH mid);exact Tail.
Qed.
Theorem claimed s who old next out:S.Step A s(P.Modify who old true next)out->S.ticket A out=S.Held who.
Proof.
 intro Step;inversion Step as[| | |start caller final ev Tick];subst.
 unfold S.advance in Tick;destruct(P.tick caller(S.reference A s))as[[raw event]|];try discriminate.
 injection Tick as Equal Event;subst out event;reflexivity.
Qed.
End Payload.
End SourceInstallPublicationTicks.
Print Assumptions SourceInstallPublicationTicks.lift.
Print Assumptions SourceInstallPublicationTicks.claimed.
