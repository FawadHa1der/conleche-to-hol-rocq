(** Queue freshness follows from unique global enqueue ownership and the
    queue's exact retained-key subset. It is not an extra runtime guard.
    The scheduler must connect its once-ready ledger to this ownership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTreeCore SourceDeferredTreeValues SourceDeferredTreeBatch
 SourceDeferredRefCalls SourceDeferredQueue.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredQueueOwnership.
Module V:=SourceDeferredTreeValues.
Module B:=SourceDeferredTreeBatch.
Module R:=SourceDeferredRefCalls.
Module Q:=SourceDeferredQueue.
Definition Own(ledger:list nat)t refs:=Q.Valid t refs /\ incl(keys t)ledger.
Lemma separate(fresh used:list nat):NoDup(fresh++used)->NoDup fresh /\ forall key,In key fresh->~In key used.
Proof.
 induction fresh as[|head rest IH];intro Unique;[split;[constructor|intros key Member;contradiction]|].
 cbn[app]in Unique;inversion Unique as[|h hs Absent Tail];subst h hs.
 destruct(IH Tail)as[RestUnique Disjoint];split.
 - constructor;[intro Member;apply Absent;apply in_or_app;left;exact Member|exact RestUnique].
 - intros key[Equal|Member]Used;[subst key;apply Absent;apply in_or_app;right;exact Used|exact(Disjoint key Member Used)].
Qed.
Theorem initial:Own[]Leaf R.initial.
Proof. split;[apply Q.initial|intros key Member;contradiction]. Qed.
Theorem enqueue owner records ledger t refs:Own ledger t refs->NoDup(records++ledger)->exists out,
 R.enqueue owner records refs=Some out /\ Own(records++ledger)(B.run records t)out.
Proof.
 intros[Good Included]Unique;destruct(separate records ledger Unique)as[FreshUnique Apart].
 assert(Fresh:B.Fresh records t).
 {split;[exact FreshUnique|intros key Member Queued;apply(Apart key Member);apply Included;exact Queued]. }
 destruct(Q.enqueue owner records t refs Good Fresh)as[out[Run[Valid[Members Size]]]].
 exists out;split;[exact Run|split;[exact Valid|intros key Member;apply Members in Member;apply in_or_app]].
 destruct Member as[New|Old];[left;exact New|right;apply Included;exact Old].
Qed.
Theorem pop owner ledger t refs:Own ledger t refs->exists out,
 R.pop owner refs=Some(out,fst(V.pop t)) /\ Own ledger(snd(V.pop t))out /\
 match fst(V.pop t)with None=>True|Some key=>In key ledger end.
Proof.
 intros[Good Included];destruct(Q.pop owner t refs Good)as[out[Run[Valid Outcome]]].
 exists out;split;[exact Run|];destruct(fst(V.pop t))as[key|]eqn:Reply.
 - destruct Outcome as[Present[Least[Members Size]]];split.
   + split;[exact Valid|intros value Member;apply Included;apply Members in Member;tauto].
   + apply Included;exact Present.
 - destruct Outcome as[Empty Same];split;[split;[exact Valid|rewrite Same;exact Included]|exact I].
Qed.
End SourceDeferredQueueOwnership.
Print Assumptions SourceDeferredQueueOwnership.enqueue.
Print Assumptions SourceDeferredQueueOwnership.pop.
