(** Complete ordered collection needs either each record's own result or
    a published earlier error. This is the precise coverage obligation
    enforced by the source shared failure limit on normal worker returns. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedPoolCollectExact.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolCovered.
Definition Failed(r:CachedPending.Result nat):=exists e,r=inl e.
Definition Covers n tab:=forall i,i<n->exists j r,j<=i /\ nth_error tab j=Some(Some r) /\ (j=i \/ Failed r).
Lemma head n tab:Covers(S n)tab->exists r,nth_error tab 0=Some(Some r).
Proof.
 intro Coverage;destruct(Coverage 0 ltac:(lia))as[j[r[Bound[At Why]]]].
 assert(j=0)by lia;subst j;exists r;exact At.
Qed.
Lemma tail n k tab:Covers(S n)(Some(inr k)::tab)->Covers n tab.
Proof.
 intros Coverage i Inside;destruct(Coverage(S i)ltac:(lia))as[j[r[Bound[At Why]]]].
 destruct j as[|j].
 - cbn[nth_error]in At;inversion At;subst r;destruct Why as[Equal|[e Error]];[lia|discriminate].
 - exists j,r;split;[lia|split;[exact At|]].
   destruct Why as[Equal|Error];[left;lia|right;exact Error].
Qed.
Lemma failed_check mode fe k pc error:CachedPending.worker mode fe k pc=inl error->
 CachedPending.fresh mode fe pc=inl error.
Proof.
 unfold CachedPending.worker;destruct(CachedPending.fresh mode fe pc)as[e|[]]eqn:Check;
 [intro Equal;injection Equal;intro;subst;reflexivity|discriminate].
Qed.
Lemma passed_check mode fe k pc out:CachedPending.worker mode fe k pc=inr out->
 out=k /\ CachedPending.fresh mode fe pc=inr tt.
Proof.
 unfold CachedPending.worker;destruct(CachedPending.fresh mode fe pc)as[e|[]]eqn:Check;
 [discriminate|intro Equal;injection Equal;intro;subst;split;reflexivity].
Qed.
Theorem collect pcs:forall mode fe j tab,CachedPoolCollectExact.Consistent mode fe pcs j tab->
 Covers(length pcs)tab->CachedPending.collect pcs tab j=CachedPending.walk mode fe pcs.
Proof.
 induction pcs as[|pc pcs IH];intros mode fe j tab Origins Coverage;[reflexivity|].
 destruct(head(length pcs)tab Coverage)as[r At].
 destruct tab as[|entry tab];[discriminate|];cbn[nth_error]in At;inversion At;subst entry.
 pose proof(Origins 0 pc r eq_refl eq_refl)as Head;rewrite Nat.add_0_r in Head;symmetry in Head.
 assert(Tail:CachedPoolCollectExact.Consistent mode fe pcs(S j)tab).
 {intros i p value At' Slot;pose proof(Origins(S i)p value At' Slot)as Row.
  replace(j+S i)with(S j+i)in Row by lia;exact Row. }
 destruct r as[error|k].
 - pose proof(failed_check mode fe j pc error Head)as Check.
   cbn[CachedPending.collect CachedPending.walk];rewrite Check;reflexivity.
 - destruct(passed_check mode fe j pc k Head)as[Equal Check];subst k.
   cbn[CachedPending.collect CachedPending.walk];rewrite Check,Nat.eqb_refl.
   exact(IH mode fe(S j)tab Tail(tail(length pcs)j tab Coverage)).
Qed.
End CachedPoolCovered.
Print Assumptions CachedPoolCovered.collect.
