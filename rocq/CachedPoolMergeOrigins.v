(** Indexed merging preserves exact worker result provenance, regardless
    of result-group order or repeated writes of the same actual check. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedPoolResults CachedPoolRowOrigins ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolMergeOrigins.
Import CachedPoolRowOrigins.
Definition Table mode fe pcs tab:=forall k r,nth_error tab k=Some(Some r)->Origin mode fe pcs k r.
Lemma initial mode fe pcs n:Table mode fe pcs(repeat None n).
Proof.
 assert(Empty:forall n k(r:CachedPending.Result nat),nth_error(repeat None n)k<>Some(Some r)).
 {intro count;induction count as[|count IH];intros[|k]r;cbn[nth_error repeat];try discriminate;apply IH. }
 intros k r Hit;exfalso;exact(Empty n k r Hit).
Qed.
Lemma put mode fe pcs tab k r:Table mode fe pcs tab->Origin mode fe pcs k r->
 Table mode fe pcs(CachedPoolResults.put(CachedPending.Result nat)tab(k,r)).
Proof.
 intros Before Value j out Hit;unfold CachedPoolResults.put in Hit;cbn[fst snd]in Hit.
 rewrite ExportRoundsSet.lookup in Hit;destruct(j=?k)eqn:Same.
 - apply Nat.eqb_eq in Same;subst j;destruct(k<?length tab);[inversion Hit;subst;exact Value|discriminate].
 - exact(Before j out Hit).
Qed.
Theorem rows mode fe pcs rs:forall tab,Rows mode fe pcs rs->Table mode fe pcs tab->
 Table mode fe pcs(fold_left(CachedPoolResults.put(CachedPending.Result nat))rs tab).
Proof.
 induction rs as[|[k r]rs IH];intros tab Origins Before;[exact Before|].
 inversion Origins as[|x xs Head Tail];subst;cbn[fold_left];apply IH;[exact Tail|apply put;assumption].
Qed.
Theorem merge mode fe pcs groups:forall tab,Forall(Rows mode fe pcs)groups->Table mode fe pcs tab->
 Table mode fe pcs(CachedPoolResults.merge(CachedPending.Result nat)tab groups).
Proof.
 induction groups as[|rs groups IH];intros tab Origins Before;[exact Before|].
 inversion Origins as[|x xs Head Tail];subst;cbn[CachedPoolResults.merge];apply IH;[exact Tail|apply rows;assumption].
Qed.
End CachedPoolMergeOrigins.
Print Assumptions CachedPoolMergeOrigins.merge.
