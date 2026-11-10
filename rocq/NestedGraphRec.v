(** The nested-class induction constructs the existing set-valued graph
    recursor. Decoding coverage and predecessor membership are derived
    from the clause kit, rather than additional graph assumptions.
    Motive typing, minor typing and the justified decoding/output-uniqueness
    alternative remain the obligations of the generated source recursor. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple GraphRec NestedClause NestedRec.
Unset Implicit Arguments.
Module NestedGraphRecursion.
Module N:=NestedClause.
Module R:=NestedRecursion.
Section Graph.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variable K:@R.Kit V F C M.
Local Abbreviation U:=(R.universe C M K).
Local Abbreviation Dec:=(R.Dec C M K).
Local Abbreviation pred:=(R.predecessors C M K).
Theorem decoding_mem:forall u d,Dec u d->u ∈ U.
Proof.
  intros u[b c t j fs][hb[hc[ht[hfit ->]]]];cbn in hb,hc,ht,hfit|-*.
  apply(R.tagged_mem C M K H b c t _ hb hc ht).
  exact(N.injection_mem C M(R.clause C M K b)H(R.trueFrame C M K b)
    (R.true_ok C M K b hb)c hc t ht j fs hfit).
Qed.
Theorem predecessors_mem:forall u,u ∈ U->forall d,Dec u d->Families.Subset C(pred d)U.
Proof.
  intros u hu[b c t j fs][hb[hc[ht[hfit he]]]]z hz;cbn in hb,hc,ht,hfit,hz.
  set(G:=fun b' c' t' y'=>y' ∈ P.app C M(R.trueCarrier C M K b' c')t').
  assert(hadm:R.admissible C M K b G(R.trueFrame C M K b)).
  { apply(R.top C M K b hb);intros;assumption. }
  pose proof(N.carrier_mem C M(R.clause C M K b)H(R.trueFrame C M K b))as hY.
  destruct(R.calls C M K b hb G(R.trueFrame C M K b)hadm(R.trueCarrier C M K b)hY c t j fs hc ht hfit z hz)
    as[b'[c'[t'[y[hb'[hc'[ht'[->[[hbb hy]|[hy|[hd[rho'[hr hy]]]]]]]]]]]]].
  - subst b';exact(R.tagged_mem C M K H b c' t' y hb hc' ht' hy).
  - exact(R.tagged_mem C M K H b' c' t' y hb' hc' ht' hy).
  - apply(R.tagged_mem C M K H b' c' t' y hb' hc' ht').
    assert(hgood:forall b'' c'' t'' y'',
      R.addOwn C M G b(N.width(R.clause C M K b))(N.indices(R.clause C M K b))(R.trueCarrier C M K b)b'' c'' t'' y''->
      R.Good C M K(fun _=>True)b'' c'' t'' y'').
    { intros b'' c'' t'' y''[hparam|[hbb[hc''[ht'' hm]]]];split;try exact I.
      - exact hparam.
      - subst b'';exact hm. }
    exact(proj1(R.claim C M K H(fun _=>True)(fun _ _ _=>I)b' hb' _ hgood rho' hr c' hc' t' ht' y hy)).
Qed.
Theorem decoding_cover:forall u,u ∈ U->exists d,Dec u d.
Proof.
  apply(R.induction C M K H(fun u=>exists d,Dec u d)).
  intros u hu[d[hd rest]];exists d;exact hd.
Qed.
Variables(outLevel:nat)(bound:V->V)(step:R.Decoding V->V->V).
Hypothesis bound_typed:forall u,u ∈ U->bound u ∈ typeU outLevel.
Hypothesis step_typed:forall u,u ∈ U->forall d,Dec u d->forall g,
  g ∈ P.piSet C M(pred d)bound->step d g ∈ bound u.
Hypothesis unique:forall u,u ∈ U->forall d d',Dec u d->Dec u d'->
  d=d' \/forall v v',v ∈ bound u->v' ∈ bound u->v=v'.
Lemma graph_step_typed:forall u,u ∈ U->forall d,Dec u d->forall g,
  g ∈ P.piSet C M(pred d)(fun j=>P.app C M(GraphRecursion.gGraph C M outLevel U Dec pred bound step)j)->
  step d g ∈ bound u.
Proof.
  intros u hu d hd g hg;apply(step_typed u hu d hd g).
  eapply(GraphRecursion.piSet_mono C M H);[|exact hg].
  intros j hj v hv;exact(GraphRecursion.gGraph_mem_B C M H outLevel U Dec pred bound step bound_typed predecessors_mem
    j v(predecessors_mem u hu d hd j hj)hv).
Qed.
Definition kit:GraphRecursion.GraphRecKit C M H outLevel U(R.Decoding V).
Proof.
  refine{|GraphRecursion.Dec:=Dec;GraphRecursion.Pred:=pred;GraphRecursion.Bound:=bound;GraphRecursion.Step:=step;
    GraphRecursion.hpred:=predecessors_mem;GraphRecursion.hbound:=bound_typed;
    GraphRecursion.hstep:=graph_step_typed;GraphRecursion.hunique:=unique;
    GraphRecursion.induction:=R.induction C M K H|}.
Defined.
Definition recursor u:=GraphRecursion.recAt C M H kit u.
Theorem recursor_mem:forall u,u ∈ U->recursor u ∈ bound u.
Proof. exact(GraphRecursion.rec_mem_B C M H kit). Qed.
Theorem recursor_equation:forall u d,Dec u d->recursor u=step d(P.graph C recursor(pred d)).
Proof. intros u d hd;apply(GraphRecursion.rec_eq C M H kit);[exact(decoding_mem u d hd)|exact hd]. Qed.
End Graph.
End NestedGraphRecursion.
Print Assumptions NestedGraphRecursion.recursor_mem.
Print Assumptions NestedGraphRecursion.recursor_equation.
