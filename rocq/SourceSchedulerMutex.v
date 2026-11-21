(** Value-level BaseMutex/Condvar control for arbitrarily many callers.
    Waiting atomically releases ownership and registers the sleeper;
    notification makes it eligible to reacquire, without granting the
    mutex. Spurious wakeups are permitted. Native platform refinement
    is separate from this synchronization primitive model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerMutex.
Inductive Phase:=Idle|Acquiring|Held|Sleeping|Reacquiring|Released.
Record State:=mkState{owner:option nat;threads:nat->Phase}.
Definition replace(ts:nat->Phase)who phase:=fun other=>if other=?who then phase else ts other.
Definition initial:=mkState None(fun _=>Idle).
Definition local s who phase:=mkState(owner s)(replace(threads s)who phase).
Definition claim s who:=mkState(Some who)(replace(threads s)who Held).
Definition leave s who phase:=mkState None(replace(threads s)who phase).
Definition begin who s:=match threads s who with
 |Idle|Released=>Some(local s who Acquiring)|_=>None end.
Definition acquire who s:=match owner s,threads s who with
 |None,Acquiring|None,Reacquiring=>Some(claim s who)|_,_=>None end.
Definition unlock who s:=match owner s,threads s who with
 |Some current,Held=>if who=?current then Some(leave s who Released)else None|_,_=>None end.
Definition wait who s:=match owner s,threads s who with
 |Some current,Held=>if who=?current then Some(leave s who Sleeping)else None|_,_=>None end.
Definition wake who s:=match threads s who with Sleeping=>Some(local s who Reacquiring)|_=>None end.
Definition notify_all s:=mkState(owner s)(fun who=>match threads s who with Sleeping=>Reacquiring|phase=>phase end).
Definition Valid s:=forall who,owner s=Some who<->threads s who=Held.
Lemma same ts who phase:replace ts who phase who=phase.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other ts who phase index:index<>who->replace ts who phase index=ts index.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem initialized:Valid initial.
Proof. intro who;split;discriminate. Qed.
Lemma quiet s who phase:Valid s->threads s who<>Held->phase<>Held->Valid(local s who phase).
Proof.
 intros Good Before After index;cbn[local owner threads];destruct(Nat.eq_dec index who)as[Equal|Different].
 - subst index;rewrite same;split;[intro Own;apply(proj1(Good who))in Own;contradiction|intro Hold;contradiction].
 - rewrite other by exact Different;apply Good.
Qed.
Lemma claimed s who:Valid s->owner s=None->Valid(claim s who).
Proof.
 intros Good Free index;cbn[claim owner threads];destruct(Nat.eq_dec index who)as[Equal|Different].
 - subst index;rewrite same;split;reflexivity.
 - rewrite other by exact Different;split.
   + intro Equal;injection Equal as Equal;congruence.
   + intro Hold;apply(proj2(Good index))in Hold;rewrite Free in Hold;discriminate.
Qed.
Lemma left s who phase:Valid s->owner s=Some who->phase<>Held->Valid(leave s who phase).
Proof.
 intros Good Own After index;cbn[leave owner threads];destruct(Nat.eq_dec index who)as[Equal|Different].
 - subst index;rewrite same;split;[discriminate|intro Hold;contradiction].
 - rewrite other by exact Different;split;[discriminate|].
   intro Hold;apply(proj2(Good index))in Hold;rewrite Own in Hold;injection Hold as Equal;congruence.
Qed.
Theorem begun who s out:Valid s->begin who s=Some out->Valid out.
Proof.
 intros Good Run;unfold begin in Run;destruct(threads s who)eqn:Before;try discriminate;
 injection Run as Out;subst out.
 all: apply quiet;[exact Good|rewrite Before;discriminate|discriminate].
Qed.
Theorem acquired who s out:Valid s->acquire who s=Some out->Valid out.
Proof.
 intros Good Run;unfold acquire in Run;destruct(owner s)eqn:Owner;[destruct(threads s who);discriminate|].
 destruct(threads s who);try discriminate;injection Run as Out;subst out;apply claimed;assumption.
Qed.
Theorem unlocked who s out:Valid s->unlock who s=Some out->Valid out.
Proof.
 intros Good Run;unfold unlock in Run;destruct(owner s)as[current|]eqn:Owner;destruct(threads s who);try discriminate.
 destruct(who=?current)eqn:Equal;[|discriminate];apply Nat.eqb_eq in Equal;subst current.
 injection Run as Out;subst out;apply left;[exact Good|exact Owner|discriminate].
Qed.
Theorem waited who s out:Valid s->wait who s=Some out->Valid out /\ owner out=None /\ threads out who=Sleeping.
Proof.
 intros Good Run;unfold wait in Run;destruct(owner s)as[current|]eqn:Owner;destruct(threads s who);try discriminate.
 destruct(who=?current)eqn:Equal;[|discriminate];apply Nat.eqb_eq in Equal;subst current.
 injection Run as Out;subst out;split;[apply left;[exact Good|exact Owner|discriminate]|split;[reflexivity|cbn[leave threads];apply same]].
Qed.
Theorem awakened who s out:Valid s->wake who s=Some out->Valid out /\ owner out=owner s /\ threads out who=Reacquiring.
Proof.
 intros Good Run;unfold wake in Run;destruct(threads s who)eqn:Before;try discriminate.
 injection Run as Out;subst out;split;[apply quiet;[exact Good|rewrite Before;discriminate|discriminate]|split;[reflexivity|cbn[local threads];apply same]].
Qed.
Theorem notified s:Valid s->Valid(notify_all s).
Proof.
 intros Good who;cbn[notify_all owner threads];pose proof(Good who)as Own.
 destruct(threads s who);exact Own||intuition discriminate.
Qed.
Inductive Step:State->State->Prop:=
 |request:forall s who out,begin who s=Some out->Step s out
 |lock:forall s who out,acquire who s=Some out->Step s out
 |release:forall s who out,unlock who s=Some out->Step s out
 |sleep:forall s who out,wait who s=Some out->Step s out
 |notify_one:forall s who out,wake who s=Some out->Step s out
 |spurious:forall s who out,wake who s=Some out->Step s out
 |notify_everyone:forall s,Step s(notify_all s)
 |notify_empty:forall s,(forall who,threads s who<>Sleeping)->Step s s.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem one s out:Valid s->Step s out->Valid out.
Proof.
 intros Good Run;destruct Run.
 - eapply begun;eassumption.
 - eapply acquired;eassumption.
 - eapply unlocked;eassumption.
 - exact(proj1(waited _ _ _ Good H)).
 - exact(proj1(awakened _ _ _ Good H)).
 - exact(proj1(awakened _ _ _ Good H)).
 - apply notified;exact Good.
 - exact Good.
Qed.
Theorem preserved s out:Runs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply one;eassumption]. Qed.
Theorem exclusive out:Runs initial out->forall first second,threads out first=Held->threads out second=Held->first=second.
Proof.
 intro Run;pose proof(preserved initial out Run initialized)as Good;intros first second First Second.
 apply(proj2(Good first))in First;apply(proj2(Good second))in Second;congruence.
Qed.
End SourceSchedulerMutex.
Print Assumptions SourceSchedulerMutex.exclusive.
Print Assumptions SourceSchedulerMutex.waited.
