(** Actual ticks preserve every already idle/returned caller. A call
    invocation preserves those phases for all distinct observers. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns SourceTypedRefGetCall SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceTypedRefAvailableFrames.
Section Values.
Context(V R:Type).
Theorem tick s caller out event observer:
 SourceTypedRefProtocol.tick caller s=Some(out,event)->SourceTypedRefGetCall.Available V R observer s->
 SourceTypedRefProtocol.threads out observer=SourceTypedRefProtocol.threads s observer.
Proof.
 intros Run Available;destruct(Nat.eq_dec observer caller)as[Equal|Different].
 - subst observer;unfold SourceTypedRefProtocol.tick in Run;destruct Available as[Idle|[answer Returned]];rewrite Idle in Run||rewrite Returned in Run;discriminate.
 - eapply SourceTypedRefThreadFrames.tick_other;[exact Run|exact Different].
Qed.
Theorem ticks s events out:SourceTypedRefTickRuns.Runs V R s events out->forall observer,
 SourceTypedRefGetCall.Available V R observer s->SourceTypedRefProtocol.threads out observer=SourceTypedRefProtocol.threads s observer.
Proof.
 intro Run;induction Run as[s|s caller event mid events out First Rest IH];intros observer Available;[reflexivity|].
 pose proof(tick s caller mid event observer First Available)as Same.
 assert(Mid:SourceTypedRefGetCall.Available V R observer mid)by(unfold SourceTypedRefGetCall.Available;rewrite Same;exact Available).
 rewrite(IH observer Mid);exact Same.
Qed.
Theorem invoke s caller op out observer:SourceTypedRefHistory.invoke V R caller op s=Some out->observer<>caller->
 SourceTypedRefGetCall.Available V R observer s->SourceTypedRefGetCall.Available V R observer out.
Proof.
 intros Run Different Available;unfold SourceTypedRefGetCall.Available;rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Run observer Different);exact Available.
Qed.
End Values.
End SourceTypedRefAvailableFrames.
Print Assumptions SourceTypedRefAvailableFrames.ticks.
