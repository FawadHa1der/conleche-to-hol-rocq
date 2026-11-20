(** Exact collection of computed phase-B checks. All real check errors
    are the serial first error; arbitrary incomplete observations can
    still expose a missing result, but cannot forge a wrong-index result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedPoolResults CachedPoolExecution
 CachedPoolRowOrigins CachedPoolMergeOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolCollectExact.
Definition Consistent mode fe pcs j tab:=forall i pc r,nth_error pcs i=Some pc->
 nth_error tab i=Some(Some r)->r=CachedPending.worker mode fe(j+i)pc.
Theorem collect pcs:forall mode fe j tab,Consistent mode fe pcs j tab->
 CachedPending.collect pcs tab j=CachedPending.walk mode fe pcs \/
 exists pos k,CachedPending.collect pcs tab j=inl(CachedPending.MissingRecord pos k).
Proof.
 induction pcs as[|pc pcs IH];intros mode fe j tab Origins;[left;reflexivity|].
 destruct tab as[|entry tab];[right;exists(CachedPending.position pc),j;reflexivity|].
 destruct entry as[r|];[|right;exists(CachedPending.position pc),j;reflexivity].
 pose proof(Origins 0 pc r eq_refl eq_refl)as Head;rewrite Nat.add_0_r in Head;subst r.
 assert(Tail:Consistent mode fe pcs(S j)tab).
 {intros i p r At Slot;pose proof(Origins(S i)p r At Slot)as Row.
  replace(j+S i)with(S j+i)in Row by lia;exact Row. }
 cbn[CachedPending.collect CachedPending.walk];unfold CachedPending.worker.
 destruct(CachedPending.fresh mode fe pc)as[err|[]];[left;reflexivity|].
 rewrite Nat.eqb_refl;apply IH;exact Tail.
Qed.
Theorem executed mode fe pcs streams out:CachedPoolExecution.run mode fe pcs streams=Some out->
 out=CachedPending.walk mode fe pcs \/ exists pos k,out=inl(CachedPending.MissingRecord pos k).
Proof.
 unfold CachedPoolExecution.run;destruct(CachedPoolExecution.gather mode fe pcs streams[])as[groups|]eqn:Gather;[|discriminate].
 intro Run;inversion Run;subst out;apply collect.
 pose proof(CachedPoolRowOrigins.gather mode fe pcs streams[]groups(Forall_nil _)Gather)as Rows.
 pose proof(CachedPoolMergeOrigins.merge mode fe pcs groups(repeat None(length pcs))Rows
  (CachedPoolMergeOrigins.initial mode fe pcs(length pcs)))as Origins.
 intros i pc r At Slot;destruct(Origins i r Slot)as[p[At' Value]].
 rewrite At in At';injection At';intro;subst p;exact Value.
Qed.
Theorem first_error mode fe pcs streams error pos:
 CachedPoolExecution.run mode fe pcs streams=Some(inl(CachedPending.CheckFailure error pos))->
 CachedPending.walk mode fe pcs=inl(CachedPending.CheckFailure error pos).
Proof.
 intro Run;destruct(executed mode fe pcs streams _ Run)as[Exact|[p[k Impossible]]];[symmetry;exact Exact|discriminate].
Qed.
End CachedPoolCollectExact.
Print Assumptions CachedPoolCollectExact.executed.
Print Assumptions CachedPoolCollectExact.first_error.
