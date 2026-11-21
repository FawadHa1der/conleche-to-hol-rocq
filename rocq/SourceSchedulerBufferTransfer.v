(** Moving a suffix from one local release buffer to the queue ledger
    preserves ownership. The source first/rest split is this operation
    with a singleton retained prefix; commit deferral retains nothing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerReadyBuffers SourceDeferredQueueOwnership.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerBufferTransfer.
Theorem moved ready queued buffers owner kept records:SourceSchedulerReadyBuffers.Valid ready queued buffers->buffers owner=kept++records->
 SourceSchedulerReadyBuffers.Valid ready(records++queued)(SourceSchedulerReadyBuffers.set buffers owner kept) /\ NoDup(records++queued).
Proof.
 intros Before Layout;destruct Before as[Unique[QueueUnique[QueueIn[Each Owned]]]].
 pose proof(Each owner)as Local;rewrite Layout in Local.
 destruct(SourceDeferredQueueOwnership.separate kept records Local)as[KeptUnique Disjoint].
 assert(RecordUnique:NoDup records).
 {eapply NoDup_app_remove_l;exact Local. }
 assert(OldMember:forall key,In key records->In key(buffers owner)).
 {intros key Member;rewrite Layout;apply in_or_app;right;exact Member. }
 assert(FreshQueue:NoDup(records++queued)).
 {apply SourceSchedulerReadyBuffers.joined;[exact RecordUnique|exact QueueUnique|intros key Member;exact(proj1(proj2(Owned owner key(OldMember key Member))))]. }
 assert(Base:SourceSchedulerReadyBuffers.Valid ready queued(SourceSchedulerReadyBuffers.set buffers owner kept)).
 {apply SourceSchedulerReadyBuffers.shrunk;[split;[exact Unique|split;[exact QueueUnique|split;[exact QueueIn|split;assumption]]]|exact KeptUnique|].
  intros key Member;rewrite Layout;apply in_or_app;left;exact Member. }
 destruct Base as[_[_[_[NextEach NextOwned]]]];split;[|exact FreshQueue].
 split;[exact Unique|split;[exact FreshQueue|split]].
 - intros key Member;apply in_app_or in Member;destruct Member as[New|Old].
   + exact(proj1(Owned owner key(OldMember key New))).
   + apply QueueIn;exact Old.
 - split;[exact NextEach|].
   intros who key Member;destruct(NextOwned who key Member)as[Included[Apart Sole]].
   split;[exact Included|split;[|exact Sole]].
   intro Queued;apply in_app_or in Queued;destruct Queued as[New|Old];[|exact(Apart Old)].
   destruct(Nat.eq_dec who owner)as[Equal|Different].
   + subst who;rewrite SourceSchedulerReadyBuffers.same in Member;exact(Disjoint key Member New).
   + rewrite SourceSchedulerReadyBuffers.other in Member by exact Different.
     apply Different;exact(proj2(proj2(Owned who key Member))owner(OldMember key New)).
Qed.
End SourceSchedulerBufferTransfer.
Print Assumptions SourceSchedulerBufferTransfer.moved.
