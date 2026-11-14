(** Exact segment lookups can only return one actual keyed chunk slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ExportRoundsKeys ExportRoundsSegment.
Import ListNotations ExportRoundsSegment.
Unset Implicit Arguments.
Module ExportRoundsLookupWitness.
Definition Witness A(s:Seg A)j v:=exists c K k,nth_error(keys s)c=Some K/\ExportRoundsKeys.idx K j=Some k/\getAt A s c k=Some v.
Lemma chunk A(s:Seg A)c j v:atC A s c j=Some v->Witness A s j v.
Proof.
 unfold atC;destruct(nth_error(keys s)c)as[K|]eqn:Key;[|discriminate];destruct(ExportRoundsKeys.idx K j)as[k|]eqn:Slot;[|discriminate].
 intro Value;exists c,K,k;auto.
Qed.
Lemma slow A fuel:forall(s:Seg A)j c v,slowFuel A fuel s j c=Some v->Witness A s j v.
Proof.
 induction fuel as[|fuel IH];intros s j c v Found;[discriminate|];cbn[slowFuel]in Found.
 destruct(c<?length(tabs s));[|discriminate].
 destruct(holds A s c j);[exact(chunk A s c j v Found)|exact(IH s j(S c)v Found)].
Qed.
Theorem get A(s:Seg A)j v:ExportRoundsSegment.get A s j=Some v->Witness A s j v.
Proof.
 unfold ExportRoundsSegment.get;destruct((findGo(starts s)j 0(length(tabs s))<?length(tabs s))&&holds A s(findGo(starts s)j 0(length(tabs s)))j);
 intro Found;[eapply chunk;exact Found|eapply slow;exact Found].
Qed.
End ExportRoundsLookupWitness.
Print Assumptions ExportRoundsLookupWitness.get.
