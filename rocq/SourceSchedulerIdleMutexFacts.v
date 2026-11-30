(** Successful idle lock acquisition derives the absence of a queue
    transaction from the real mutex owner and shared scheduler invariant.
    These are consequences of the primitive result, not extra guards on
    the source worker. The exact resulting per-thread phases are exposed. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceSchedulerIdleMutexFacts.
Module M:=SourceSchedulerMutex.
Module K:=SourceSchedulerDeferredLock.
Module S:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Theorem requested who s out:M.begin who s=Some out->M.owner out=M.owner s /\ M.threads out who=M.Acquiring.
Proof.
 unfold M.begin;destruct(M.threads s who);try discriminate;intro Run;injection Run as Equal;subst out;
 split;[reflexivity|cbn[M.local M.threads];apply M.same|reflexivity|cbn[M.local M.threads];apply M.same].
Qed.
Theorem acquired who s out:M.acquire who s=Some out->M.owner s=None /\ M.owner out=Some who /\ M.threads out who=M.Held.
Proof.
 unfold M.acquire;destruct(M.owner s)eqn:Owner;destruct(M.threads s who);try discriminate;intro Run;injection Run as Equal;subst out;
 split;[reflexivity|split;[reflexivity|cbn[M.claim M.threads];apply M.same]|reflexivity|split;[reflexivity|cbn[M.claim M.threads];apply M.same]].
Qed.
Theorem unlocked who s out:M.unlock who s=Some out->M.owner out=None /\ M.threads out who=M.Released.
Proof.
 unfold M.unlock;destruct(M.owner s)as[current|];destruct(M.threads s who);try discriminate;destruct(who=?current);try discriminate;
 intro Run;injection Run as Equal;subst out;split;[reflexivity|cbn[M.leave M.threads];apply M.same].
Qed.
Theorem sleeping who s out:M.wait who s=Some out->M.owner out=None /\ M.threads out who=M.Sleeping.
Proof.
 unfold M.wait;destruct(M.owner s)as[current|];destruct(M.threads s who);try discriminate;destruct(who=?current);try discriminate;
 intro Run;injection Run as Equal;subst out;split;[reflexivity|cbn[M.leave M.threads];apply M.same].
Qed.
Theorem inactive s:K.Valid s->M.owner(K.mutex s)=None->K.active s=None.
Proof. intros[Mutex[Queue Active]]Free;destruct(K.active s)eqn:At;[congruence|reflexivity]. Qed.
Section Payload.
Context(V:Type).
Theorem transaction hash base gate ds jobs s:
 S.Valid V hash base gate ds jobs s->K.active(N.control(S.raw V s))=None->S.transaction V s=None.
Proof.
 intros[Routing[Raw Related]]Inactive;unfold S.Related in Related;destruct(S.transaction V s)as[tx|]eqn:At;[destruct Related as[Active Rest];congruence|reflexivity].
Qed.
Theorem before_acquire hash base gate ds jobs s who out:
 S.Valid V hash base gate ds jobs s->M.acquire who(K.mutex(N.control(S.raw V s)))=Some out->
 K.active(N.control(S.raw V s))=None /\ S.transaction V s=None.
Proof.
 intros Before Run;pose proof(proj1(acquired who _ out Run))as Free.
 assert(Inactive:K.active(N.control(S.raw V s))=None).
 { apply inactive;[exact(proj1(proj1(proj2 Before)))|exact Free]. }
 split;[exact Inactive|eapply transaction;[exact Before|exact Inactive]].
Qed.
End Payload.
End SourceSchedulerIdleMutexFacts.
Print Assumptions SourceSchedulerIdleMutexFacts.before_acquire.
