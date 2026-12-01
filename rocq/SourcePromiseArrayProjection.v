(** A shared promise-array execution projects to an actual protocol
    execution at every retained index. Other indices contribute stuttering.
    This supplies resolver histories across fine-grained worker steps. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourcePromiseArrayProjection.
Module P:=SourcePromiseProtocol.
Module H:=SourcePromiseArrayHistory.
Section Payload.
Context(A:Type).
Theorem append before mid after:P.Runs A before mid->P.Runs A mid after->P.Runs A before after.
Proof.
 intro Run;induction Run as[s|s who value mid out Invoke Run IH|s who event mid out Tick Run IH];intro Rest.
 - exact Rest.
 - eapply P.call;[exact Invoke|apply IH;exact Rest].
 - eapply P.step;[exact Tick|apply IH;exact Rest].
Qed.
Theorem one states out:H.Step A states out->forall key before,nth_error states key=Some before->
 exists after,nth_error out key=Some after /\ P.Runs A before after.
Proof.
 intros Actual;destruct Actual as[states index selected after At Run];intros key before Lookup.
 destruct(Nat.eq_dec key index)as[Equal|Different].
 - subst key;rewrite At in Lookup;injection Lookup as Equal;subst before.
   exists after;split;[eapply H.same;exact At|exact Run].
 - exists before;split;[rewrite H.other by exact Different;exact Lookup|constructor].
Qed.
Theorem history states out:H.Runs A states out->forall key before,nth_error states key=Some before->
 exists after,nth_error out key=Some after /\ P.Runs A before after.
Proof.
 intro Run;induction Run as[states|states mid out First Rest IH];intros key before Lookup.
 - exists before;split;[exact Lookup|constructor].
 - destruct(one states mid First key before Lookup)as[next[At FirstRun]].
   destruct(IH key next At)as[after[Final LastRun]];exists after;split;[exact Final|eapply append;[exact FirstRun|exact LastRun]].
Qed.
End Payload.
End SourcePromiseArrayProjection.
