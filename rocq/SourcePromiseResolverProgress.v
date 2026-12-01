(** A resolver can finish with an occupied mutex: advance its actual
    current holder to unlock, then finish the newly invoked caller.
    Other pending resolvers need not be absent. This is constructive
    finite progress, not a fairness or arbitrary-schedule termination claim. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseAtomic SourcePromiseReady.
Unset Implicit Arguments.
Module SourcePromiseResolverProgress.
Module P:=SourcePromiseProtocol.
Module C:=SourcePromiseAtomic.
Section Payload.
Context(A:Type).
Definition Available who s:=P.threads A s who=P.Idle A \/ P.threads A s who=P.Done A.
Definition Call who value s out:=exists start,P.invoke A who value s=Some start /\
 P.Runs A start out /\ P.threads A out who=P.Done A.
Lemma held s owner:P.Good A s->P.mutex A s=Some owner->exists out,
 C.drive A 3 owner s=Some out /\ P.mutex A out=None /\ P.threads A out owner=P.Done A.
Proof.
 destruct s as[stored mutex threads];cbn[P.Good P.mutex P.threads P.stored];intros[Owners Empty]Lock;subst mutex.
 assert(Own:P.owns A(threads owner)=true)by(apply(proj2(Owners owner));reflexivity).
 destruct(threads owner)eqn:Phase;cbn[P.owns]in Own;try discriminate.
 all:destruct stored.
 all:repeat first[progress cbv[C.drive C.done P.tick P.update P.change P.stored P.mutex P.threads P.replace]|rewrite Phase|rewrite Nat.eqb_refl].
 all:eexists;split;[reflexivity|split;[reflexivity|rewrite ?Nat.eqb_refl;reflexivity]].
Qed.
Lemma fast s who value:P.mutex A s=None->P.threads A s who=P.Fast A value->exists out,
 C.drive A 5 who s=Some out /\ P.stored A out=C.first A(P.stored A s)value /\
 P.mutex A out=None /\ P.threads A out who=P.Done A.
Proof.
 destruct s as[stored mutex threads];cbn[P.mutex P.threads P.stored];intros Lock Phase;subst mutex.
 destruct stored.
 all:repeat first[progress cbv[C.drive C.done P.tick P.update P.change P.stored P.mutex P.threads P.replace C.first]|rewrite Phase|rewrite Nat.eqb_refl].
 all:eexists;split;[reflexivity|repeat split;rewrite ?Nat.eqb_refl;reflexivity].
Qed.
Theorem complete who value s:P.Good A s->Available who s->exists out,
 Call who value s out /\ P.Runs A s out /\ P.Good A out /\ P.mutex A out=None /\
 Available who out /\ exists stored,P.stored A out=Some stored.
Proof.
 intros Good Ready.
 set(start:=P.update A s who(P.Fast A value)).
 assert(Invoke:P.invoke A who value s=Some start).
 { unfold P.invoke;destruct Ready as[Idle|Done];rewrite Idle||rewrite Done;reflexivity. }
 assert(StartGood:P.Good A start)by(eapply P.invoke_good;[exact Good|exact Invoke]).
 assert(Started:P.threads A start who=P.Fast A value)by(unfold start,P.update,P.change;cbn[P.threads];apply P.same).
 assert(Released:exists ready,P.Runs A start ready /\ P.Good A ready /\ P.mutex A ready=None /\ P.threads A ready who=P.Fast A value).
 { destruct(P.mutex A start)as[owner|]eqn:Lock.
   - assert(Different:who<>owner).
     { intro Equal;subst owner;pose proof(proj2(proj1 StartGood who)Lock)as Own;rewrite Started in Own;discriminate. }
     destruct(held start owner StartGood Lock)as[ready[Drive[Unlocked Done]]].
     pose proof(C.drive_history A 3 owner start ready Drive)as History.
     exists ready;split;[exact History|split;[exact(proj1(P.first_wins A start ready History StartGood))|split;[exact Unlocked|]]].
     rewrite(SourcePromiseReady.drive_frame A 3 owner start ready Drive who Different);exact Started.
   - exists start;split;[constructor|split;[exact StartGood|split;assumption]]. }
 destruct Released as[ready[Release[ReadyGood[Unlocked Pending]]]].
 destruct(fast ready who value Unlocked Pending)as[out[Drive[Stored[Free Done]]]].
 pose proof(C.drive_history A 5 who ready out Drive)as Finish.
 assert(Join:forall before mid after,P.Runs A before mid->P.Runs A mid after->P.Runs A before after).
 { intros before mid after Run;induction Run;intro Rest;[exact Rest|eapply P.call;[exact H|apply IHRun;exact Rest]|eapply P.step;[exact H|apply IHRun;exact Rest]]. }
 assert(Actual:P.Runs A start out)by(eapply Join;[exact Release|exact Finish]).
 exists out;split;[exists start;split;[exact Invoke|split;assumption]|].
 split;[eapply P.call;[exact Invoke|exact Actual]|].
 split;[exact(proj1(P.first_wins A start out Actual StartGood))|split;[exact Free|split;[right;exact Done|]]].
 rewrite Stored;unfold C.first;destruct(P.stored A ready);eexists;reflexivity.
Qed.
End Payload.
End SourcePromiseResolverProgress.
