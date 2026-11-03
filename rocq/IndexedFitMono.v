(** The executed accessibility witness preserves the very same constructor
    fields and result index across tuple inclusion, not just its injection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  Syntax Denotes Semantics HoleMono IndexedCtor IndexedCtorAccess ConstructorDecoding.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedFitMonotonicity.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr))(bound:V).
Hypothesis accessible:IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results bound.
Theorem fits_mono:forall x y,Tuples.InTupleSpace C M w k indices x->Tuples.InTupleSpace C M w k indices y->
  Tuples.TupleLe C M k indices x y->forall m i j fs xs,m<k->i ∈ indices m->
  IndexedConstructorAccess.FitsAt C M H cval env phi u frame fields results x m i j fs xs->
  IndexedConstructorAccess.FitsAt C M H cval env phi u frame fields results y m i j fs xs.
Proof.
  intros x y hx hy hxy m i j fs xs hm hi hf.
  destruct(accessible x hx m i j fs xs hm hi hf)as[b[g[hb[hg ht]]]];apply(ht y hy).
  intros q hq;destruct(hg q hq)as[hqm[hqi hqx]];split;[exact hqm|split;[exact hqi|exact(hxy _ hqm _ hqi _ hqx)]].
Qed.
Theorem fit_mono:forall x y,Tuples.InTupleSpace C M w k indices x->Tuples.InTupleSpace C M w k indices y->
  Tuples.TupleLe C M k indices x y->forall m i j xs,m<k->i ∈ indices m->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results x m i j xs->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results y m i j xs.
Proof.
  intros x y hx hy hxy m i j xs hm hi[hj[hfit hidx]].
  assert(hfs:nth_error(fields m)j=Some(nth j(fields m)[]))by(apply nth_error_nth';exact hj).
  destruct(fits_mono x y hx hy hxy m i j(nth j(fields m)[])xs hm hi(conj hfs(conj hfit hidx)))as[he[hyfit hyidx]];split;[exact hj|auto].
Qed.
End Fit.
End IndexedFitMonotonicity.
Print Assumptions IndexedFitMonotonicity.fit_mono.
