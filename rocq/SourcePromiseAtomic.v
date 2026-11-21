(** A resolve call on an available mutex has a computed finite run of
    the two-check promise protocol. Repeated resolution preserves the
    first value, including cancellation's empty payload. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePromiseProtocol.
Unset Implicit Arguments.
Module SourcePromiseAtomic.
Module P:=SourcePromiseProtocol.
Section Payload.
Context(A:Type).
Definition done(p:P.Phase A):=match p with P.Done _=>true|_=>false end.
Fixpoint drive fuel w(s:P.State A):option(P.State A):=match fuel with
 |0=>None|S fuel=>match P.tick A w s with
  |None=>None|Some(out,event)=>if done(P.threads A out w)then Some out else drive fuel w out end end.
Definition run w value s:=match P.invoke A w value s with None=>None|Some start=>drive 5 w start end.
Definition first(old:option(option A))(next:option A):=match old with Some value=>Some value|None=>Some next end.
Theorem drive_history fuel w:forall s out,drive fuel w s=Some out->P.Runs A s out.
Proof.
 induction fuel;intros s out Run;[discriminate|].
 cbn[drive]in Run;destruct(P.tick A w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(done(P.threads A mid w));[inversion Run;subst mid;eapply P.step;[exact Tick|constructor]|
 eapply P.step;[exact Tick|apply IHfuel;exact Run]].
Qed.
Theorem history w value s out:run w value s=Some out->P.Runs A s out.
Proof.
 unfold run;destruct(P.invoke A w value s)as[start|]eqn:Call;[|discriminate].
 intro Run;eapply P.call;[exact Call|eapply drive_history;exact Run].
Qed.
Theorem completes w value s:P.mutex A s=None->
 (P.threads A s w=P.Idle A \/ P.threads A s w=P.Done A)->exists out,
 run w value s=Some out /\ P.stored A out=first(P.stored A s)value /\
 P.mutex A out=None /\ P.threads A out w=P.Done A.
Proof.
 destruct s as[stored mutex threads];cbn[P.mutex P.threads P.stored];intros Lock Phase;subst mutex.
 destruct Phase as[Idle|Done];unfold run,P.invoke;cbn[P.threads];[rewrite Idle|rewrite Done].
 all:destruct stored.
 all:repeat first[progress cbv[drive P.tick done P.update P.change P.stored P.mutex P.threads P.replace first]|rewrite Nat.eqb_refl].
 all:eexists;split;[reflexivity|repeat split;rewrite ?Nat.eqb_refl;reflexivity].
Qed.
Theorem complete_good w value s:P.Good A s->P.mutex A s=None->
 (P.threads A s w=P.Idle A \/ P.threads A s w=P.Done A)->exists out,
 run w value s=Some out /\ P.Runs A s out /\ P.Good A out /\
 P.stored A out=first(P.stored A s)value /\ P.mutex A out=None /\ P.threads A out w=P.Done A.
Proof.
 intros Valid Lock Phase;destruct(completes w value s Lock Phase)as[out[Run[Stored[Unlocked Done]]]].
 pose proof(history w value s out Run)as Trace.
 exists out;split;[exact Run|split;[exact Trace|split;[exact(proj1(P.first_wins A s out Trace Valid))|]]].
 split;[exact Stored|split;assumption].
Qed.
End Payload.
End SourcePromiseAtomic.
Print Assumptions SourcePromiseAtomic.complete_good.
