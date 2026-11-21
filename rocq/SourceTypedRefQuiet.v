(** A caller outside a reference operation is idle or retains a returned
    reply. Other callers' operations and reference ticks preserve this
    condition, and it suffices for a fresh actual invocation. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefAwait.
Unset Implicit Arguments.
Module SourceTypedRefQuiet.
Section Values.
Context(V R:Type).
Definition Quiet(phase:SourceTypedRefProtocol.Phase V R):Prop:=
 phase=SourceTypedRefProtocol.Idle\/exists reply,phase=SourceTypedRefProtocol.Returned reply.
Theorem no_tick s who:Quiet(SourceTypedRefProtocol.threads s who)->SourceTypedRefProtocol.tick who s=None.
Proof. intros[Idle|[reply Returned]];unfold SourceTypedRefProtocol.tick;[rewrite Idle|rewrite Returned];reflexivity. Qed.
Theorem available s who op:Quiet(SourceTypedRefProtocol.threads s who)->exists out,SourceTypedRefHistory.invoke V R who op s=Some out.
Proof. intros[Idle|[reply Returned]];unfold SourceTypedRefHistory.invoke;[rewrite Idle|rewrite Returned];eexists;reflexivity. Qed.
Theorem one call who s out:SourceTypedRefAwait.Step V R call who s out->Quiet(SourceTypedRefProtocol.threads s who)->Quiet(SourceTypedRefProtocol.threads out who).
Proof.
 intro Run;destruct Run as[s out event Tick|s caller op out Different Invoke|s caller out event Different Tick];intro Before.
 - rewrite(no_tick s who Before)in Tick;discriminate.
 - rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Invoke who Different);exact Before.
 - rewrite(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different);exact Before.
Qed.
Theorem history call who s out:SourceTypedRefAwait.Runs V R call who s out->Quiet(SourceTypedRefProtocol.threads s who)->Quiet(SourceTypedRefProtocol.threads out who).
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
End Values.
End SourceTypedRefQuiet.
Print Assumptions SourceTypedRefQuiet.history.
