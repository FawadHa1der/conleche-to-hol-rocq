(** Every finite mutex execution has finitely many non-idle callers.
    This gives a constructive notification choice: wake an actual sleeper
    or prove that the primitive has no sleeper to wake. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerMutexFinite.
Definition Supports ids s:=forall who,~In who ids->SourceSchedulerMutex.threads s who=SourceSchedulerMutex.Idle.
Definition Good s:=exists ids,Supports ids s.
Theorem initialized:Good SourceSchedulerMutex.initial.
Proof. exists[];intros who Outside;reflexivity. Qed.
Lemma changed ids s who phase owner:Supports ids s->
 Supports(who::ids)(SourceSchedulerMutex.mkState owner(SourceSchedulerMutex.replace(SourceSchedulerMutex.threads s)who phase)).
Proof.
 intros Before other Outside;cbn[SourceSchedulerMutex.threads];rewrite SourceSchedulerMutex.other.
 - apply Before;intro Inside;apply Outside;right;exact Inside.
 - intro Same;subst other;apply Outside;left;reflexivity.
Qed.
Theorem one s out:SourceSchedulerMutex.Step s out->Good s->Good out.
Proof.
 intro Run;destruct Run as[s who out Call|s who out Call|s who out Call|s who out Call|s who out Call|s who out Call|s|s Empty];intros[ids Before].
 - unfold SourceSchedulerMutex.begin in Call;destruct(SourceSchedulerMutex.threads s who);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - unfold SourceSchedulerMutex.acquire in Call;destruct(SourceSchedulerMutex.owner s);[destruct(SourceSchedulerMutex.threads s who);discriminate|];destruct(SourceSchedulerMutex.threads s who);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - unfold SourceSchedulerMutex.unlock in Call;destruct(SourceSchedulerMutex.owner s)as[current|];destruct(SourceSchedulerMutex.threads s who);try discriminate;destruct(who=?current);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - unfold SourceSchedulerMutex.wait in Call;destruct(SourceSchedulerMutex.owner s)as[current|];destruct(SourceSchedulerMutex.threads s who);try discriminate;destruct(who=?current);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - unfold SourceSchedulerMutex.wake in Call;destruct(SourceSchedulerMutex.threads s who);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - unfold SourceSchedulerMutex.wake in Call;destruct(SourceSchedulerMutex.threads s who);try discriminate;injection Call as Out;subst out;exists(who::ids);apply changed;exact Before.
 - exists ids;intros who Outside;cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.threads];rewrite(Before who Outside);reflexivity.
 - exists ids;exact Before.
Qed.
Theorem history s out:SourceSchedulerMutex.Runs s out->Good s->Good out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Lemma sleepers ids s:
 (exists who,In who ids /\ SourceSchedulerMutex.threads s who=SourceSchedulerMutex.Sleeping)\/
 (forall who,In who ids->SourceSchedulerMutex.threads s who<>SourceSchedulerMutex.Sleeping).
Proof.
 induction ids as[|head rest IH];[right;intros who Inside;contradiction|].
 destruct(SourceSchedulerMutex.threads s head)eqn:At;
 try(left;exists head;split;[left;reflexivity|exact At]);
 destruct IH as[[who[Inside Sleeping]]|Absent].
 all: try(left;exists who;split;[right;exact Inside|exact Sleeping]).
 all: right;intros who[Same|Inside];[subst who;rewrite At;discriminate|apply Absent;exact Inside].
Qed.
Theorem notify s:Good s->
 (exists who out,SourceSchedulerMutex.wake who s=Some out)\/
 (forall who,SourceSchedulerMutex.threads s who<>SourceSchedulerMutex.Sleeping).
Proof.
 intros[ids Support];destruct(sleepers ids s)as[[who[Inside Sleeping]]|Absent].
 - left;exists who,(SourceSchedulerMutex.local s who SourceSchedulerMutex.Reacquiring);unfold SourceSchedulerMutex.wake;rewrite Sleeping;reflexivity.
 - right;intro who;destruct(in_dec Nat.eq_dec who ids)as[Inside|Outside];[apply Absent;exact Inside|rewrite(Support who Outside);discriminate].
Qed.
End SourceSchedulerMutexFinite.
Print Assumptions SourceSchedulerMutexFinite.notify.
