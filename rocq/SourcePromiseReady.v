(** Completed promise calls leave all thread phases idle/done and the
    mutex free. Any later cleanup resolver therefore has a finite call,
    preserving an already published value by the first-wins protocol. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseAtomic.
Unset Implicit Arguments.
Module SourcePromiseReady.
Module P:=SourcePromiseProtocol.
Module C:=SourcePromiseAtomic.
Section Payload.
Context(A:Type).
Definition Ready s:=P.Good A s /\ P.mutex A s=None /\
 forall w,P.threads A s w=P.Idle A \/ P.threads A s w=P.Done A.
Theorem initial:Ready(P.initial A).
Proof. split;[apply P.initial_good|split;[reflexivity|intro;left;reflexivity]]. Qed.
Lemma invoke_frame s w value out:P.invoke A w value s=Some out->forall j,j<>w->
 P.threads A out j=P.threads A s j.
Proof.
 unfold P.invoke;destruct(P.threads A s w);try discriminate;intros Run j Different;
 inversion Run;subst out;unfold P.update,P.change;cbn[P.threads];apply P.other;exact Different.
Qed.
Lemma tick_frame s w out event:P.tick A w s=Some(out,event)->forall j,j<>w->
 P.threads A out j=P.threads A s j.
Proof.
 unfold P.tick;destruct(P.threads A s w);try discriminate;
 try(destruct(P.stored A s));try(destruct(P.mutex A s));intros Run j Different;
 inversion Run;subst out event;try reflexivity;unfold P.update,P.change;cbn[P.threads];apply P.other;exact Different.
Qed.
Lemma drive_frame fuel w:forall s out,C.drive A fuel w s=Some out->forall j,j<>w->
 P.threads A out j=P.threads A s j.
Proof.
 induction fuel;intros s out Run j Different;[discriminate|].
 cbn[C.drive]in Run;destruct(P.tick A w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.done A(P.threads A mid w)).
 - inversion Run;subst out;exact(tick_frame s w mid event Tick j Different).
 - rewrite(IHfuel mid out Run j Different);exact(tick_frame s w mid event Tick j Different).
Qed.
Theorem frame w value s out:C.run A w value s=Some out->forall j,j<>w->
 P.threads A out j=P.threads A s j.
Proof.
 unfold C.run;destruct(P.invoke A w value s)as[start|]eqn:Call;[|discriminate].
 intros Run j Different;rewrite(drive_frame 5 w start out Run j Different);exact(invoke_frame s w value start Call j Different).
Qed.
Theorem complete w value s:Ready s->exists out,C.run A w value s=Some out /\ Ready out /\
 P.stored A out=C.first A(P.stored A s)value.
Proof.
 intros[Good[Lock Quiet]];destruct(C.complete_good A w value s Good Lock(Quiet w))
 as[out[Run[Trace[Valid[Stored[Unlocked Done]]]]]].
 exists out;split;[exact Run|split;[|exact Stored]].
 split;[exact Valid|split;[exact Unlocked|]].
 intro j;destruct(Nat.eq_dec j w)as[->|Different];[right;exact Done|].
 rewrite(frame w value s out Run j Different);apply Quiet.
Qed.
Theorem preserves w value s out:Ready s->C.run A w value s=Some out->Ready out.
Proof.
 intros Before Run;destruct(complete w value s Before)as[next[Computed[Valid Stored]]].
 rewrite Run in Computed;injection Computed as Equal;subst next;exact Valid.
Qed.
End Payload.
End SourcePromiseReady.
Print Assumptions SourcePromiseReady.complete.
