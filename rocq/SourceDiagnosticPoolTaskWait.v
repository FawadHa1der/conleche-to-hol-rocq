(** Ordered waits compute to completion once the concrete workers have
    returned. Every accumulated row comes from its actual task slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolTaskInvariant SourceDiagnosticPoolReferences.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTaskWait.
Import SourceDiagnosticPoolTasks.
Lemma joined_bound s:Good s->joined s<=length(P.workers(pool s)).
Proof. intros[Spawn[_[Joined _]]];lia. Qed.
Lemma shape s out:wait s=Some out->pool out=pool s /\ joined out=S(joined s) /\ waiting out=true.
Proof.
 unfold wait;destruct(waiting s);[|discriminate];destruct(nth_error(P.workers(pool s))(joined s))as[t|];[|discriminate].
 destruct(P.done t);[|discriminate];intro Run;inversion Run;subst out;repeat split;reflexivity.
Qed.
Lemma none s:Good s->waiting s=true->P.finished(pool s)=true->wait s=None->joined s=length(P.workers(pool s)).
Proof.
 intros Valid Waiting Finished Run;pose proof(joined_bound s Valid)as Bound.
 unfold wait in Run;rewrite Waiting in Run;destruct(nth_error(P.workers(pool s))(joined s))as[t|]eqn:At.
 - assert(Done:P.done t=true).
   {unfold P.finished in Finished;apply forallb_forall with(x:=t)in Finished;[exact Finished|eapply nth_error_In;exact At]. }
   rewrite Done in Run;discriminate.
 - apply nth_error_None in At;lia.
Qed.
Fixpoint drain fuel s:=match fuel with 0=>s|S fuel=>match wait s with None=>s|Some out=>drain fuel out end end.
Theorem trace mode fe pcs fuel:forall s,Runs mode fe pcs s(drain fuel s).
Proof.
 induction fuel;intro s;[constructor|cbn[drain];destruct(wait s)as[out|]eqn:WaitRun;[|constructor]].
 eapply more with(action:=Wait);[exact WaitRun|apply IHfuel].
Qed.
Theorem terminated fuel:forall s,Good s->waiting s=true->P.finished(pool s)=true->
 length(P.workers(pool s))-joined s<=fuel->joined(drain fuel s)=length(P.workers(pool(drain fuel s))) /\ waiting(drain fuel s)=true.
Proof.
 induction fuel;intros s Valid Waiting Finished Bound;cbn[drain].
 - pose proof(joined_bound s Valid);split;[lia|exact Waiting].
 - destruct(wait s)as[out|]eqn:Wait.
   + destruct(shape s out Wait)as[Pool[Joined WaitingOut]].
     pose proof(SourceDiagnosticPoolTaskInvariant.wait s out Valid Wait)as GoodOut.
     apply IHfuel;try assumption.
     * rewrite Pool;exact Finished.
     * pose proof(joined_bound out GoodOut)as Limit;rewrite Pool,Joined in Limit|-*;lia.
   + split;[eapply none;eauto|exact Waiting].
Qed.
Theorem finishes pcs fuel s:Good s->waiting s=true->P.finished(pool s)=true->
 length(P.workers(pool s))-joined s<=fuel->exists result,finish pcs(drain fuel s)=Some result.
Proof.
 intros Valid Waiting Finished Bound;destruct(terminated fuel s Valid Waiting Finished Bound)as[Joined WaitingOut].
 unfold finish;rewrite WaitingOut,Joined,Nat.eqb_refl;cbn[andb];eexists;reflexivity.
Qed.
End SourceDiagnosticPoolTaskWait.
Print Assumptions SourceDiagnosticPoolTaskWait.terminated.
Print Assumptions SourceDiagnosticPoolTaskWait.finishes.
