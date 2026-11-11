(** NestRecCls.lean: transport node induction to the generated recursor's
    classes. Several positivity nodes may represent the same class; each
    call only needs a related callee node among the caller's predecessors. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge UnionRec NestedClause NestedRec NestedNodeInd.
Unset Implicit Arguments.
Module NestedClassInd.
Section Classes.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable nodes:@NestedNodeInd.Data V F C M.
Variables(count:nat)(selected:nat->Prop)(related:nat->nat->Prop)(component:nat->nat->nat)
  (constructors:nat->nat)(indices carrier:nat->V)(injection:nat->nat->list V->V)
  (fits:nat->V->nat->list V->Prop)(predecessors:nat*(nat*list V)->V).
Hypothesis covered:forall c,c<count->selected c->exists b,related c b.
Hypothesis node_bound:forall c b,c<count->related c b->b<NestedNodeInd.count C M nodes.
Hypothesis member_bound:forall c b,c<count->related c b->component c b<NestedClause.width(NestedNodeInd.clause C M nodes b).
Hypothesis index_equal:forall c b,c<count->related c b->indices c=NestedClause.indices(NestedNodeInd.clause C M nodes b)(component c b).
Hypothesis carrier_equal:forall c b,c<count->related c b->carrier c=NestedNodeInd.carrier C M nodes b(component c b).
Hypothesis injection_equal:forall c b,c<count->related c b->forall j fs,
  injection c j fs=NestedClause.injection(NestedNodeInd.clause C M nodes b)(component c b)j fs.
Hypothesis constructor_bound:forall c b,c<count->related c b->forall t j fs,
  NestedClause.fits(NestedNodeInd.clause C M nodes b)(NestedNodeInd.frame C M nodes b)
    (NestedNodeInd.carrier C M nodes b)t(component c b)j fs->j<constructors c.
Hypothesis fitted:forall c b,c<count->related c b->forall t j fs,
  NestedClause.fits(NestedNodeInd.clause C M nodes b)(NestedNodeInd.frame C M nodes b)
    (NestedNodeInd.carrier C M nodes b)t(component c b)j fs->fits c t j fs.
Hypothesis calls:forall c b,c<count->related c b->forall t j fs,
  P.mem C t(NestedClause.indices(NestedNodeInd.clause C M nodes b)(component c b))->
  NestedClause.fits(NestedNodeInd.clause C M nodes b)(NestedNodeInd.frame C M nodes b)
    (NestedNodeInd.carrier C M nodes b)t(component c b)j fs->
  forall v,P.mem C v(predecessors(c,(j,fs)))->exists c' t' y,c'<count /\
    v=UnionRecursion.tagged C M c' t' y /\exists b',related c' b' /\
    P.mem C(NestedRecursion.tagged C M b'(component c' b')t' y)
      (NestedNodeInd.predecessors C M nodes(NestedRecursion.Build_Decoding V b(component c b)t j fs)).
Definition Decoded u(e:nat*(nat*list V)):=fst e<count /\fst(snd e)<constructors(fst e) /\
  exists t,P.mem C t(indices(fst e)) /\fits(fst e)t(fst(snd e))(snd(snd e)) /\
    u=UnionRecursion.tagged C M(fst e)t(injection(fst e)(fst(snd e))(snd(snd e))).
Theorem induction:forall Q:V->Prop,
  (forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->
    (exists e,Decoded u e /\forall v,P.mem C v(predecessors e)->Q v)->Q u)->
  forall c,c<count->selected c->forall t,P.mem C t(indices c)->forall x,
    P.mem C x(P.app C M(carrier c)t)->Q(UnionRecursion.tagged C M c t x).
Proof.
  intros Q step.
  set(back:=fun v=>forall c b,c<count->related c b->forall t x,
    v=NestedRecursion.tagged C M b(component c b)t x->Q(UnionRecursion.tagged C M c t x)).
  assert(all_nodes:forall b m t x,b<NestedNodeInd.count C M nodes->
    m<NestedClause.width(NestedNodeInd.clause C M nodes b)->
    P.mem C t(NestedClause.indices(NestedNodeInd.clause C M nodes b)m)->
    P.mem C x(P.app C M(NestedNodeInd.carrier C M nodes b m)t)->
    back(NestedRecursion.tagged C M b m t x)).
  { apply(NestedNodeInd.induction C M nodes back).
    intros b0 m0 t0 j fs hb hm ht fit prior c b hc rel t x equal.
    apply(NestedRecursion.tagged_inj C M H)in equal as[eqb[eqm[eqt eqx]]].
    subst b m0 t x.
    apply step.
    - apply(UnionRecursion.tagged_mem C M H count indices carrier c t0 _ hc).
      + rewrite(index_equal c b0 hc rel);exact ht.
      + rewrite(carrier_equal c b0 hc rel).
        exact(NestedNodeInd.injection_mem C M nodes b0(component c b0)t0 j fs hb hm ht fit).
    - exists(c,(j,fs));split.
      + split;[exact hc|split;[exact(constructor_bound c b0 hc rel t0 j fs fit)|]].
        exists t0;cbn[fst snd];split;[rewrite(index_equal c b0 hc rel);exact ht|split].
        * exact(fitted c b0 hc rel t0 j fs fit).
        * cbn[fst snd];rewrite(injection_equal c b0 hc rel);reflexivity.
      + intros v hv;destruct(calls c b0 hc rel t0 j fs ht fit v hv)
          as[c'[t'[y[hc'[equal[b'[rel' member]]]]]]].
        subst v;exact(prior _ member c' b' hc' rel' t' y eq_refl). }
  intros c hc chosen t ht x hx;destruct(covered c hc chosen)as[b rel].
  exact(all_nodes b(component c b)t x(node_bound c b hc rel)(member_bound c b hc rel)
    ltac:(rewrite <-(index_equal c b hc rel);exact ht)
    ltac:(rewrite <-(carrier_equal c b hc rel);exact hx)c b hc rel t x eq_refl).
Qed.
Hypothesis unguarded:forall c,c<count->~selected c->indices c=P.empty C M.
Theorem whole_induction:forall Q:V->Prop,
  (forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->
    (exists e,Decoded u e /\forall v,P.mem C v(predecessors e)->Q v)->Q u)->
  forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->Q u.
Proof.
  intros Q step u hu;apply(UnionRecursion.mem_unionSet C M H)in hu
    as[c[hc[t[ht[x[hx ->]]]]]].
  destruct(P.classic M(selected c))as[chosen|absent].
  - exact(induction Q step c hc chosen t ht x hx).
  - rewrite(unguarded c hc absent)in ht;exact(False_rect _ (P.not_mem_empty M H t ht)).
Qed.
Theorem decoding_cover:forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->
  exists e,Decoded u e.
Proof.
  apply(whole_induction(fun u=>exists e,Decoded u e)).
  intros u hu[e[decoded prior]];exists e;exact decoded.
Qed.
End Classes.
End NestedClassInd.
Print Assumptions NestedClassInd.induction.
Print Assumptions NestedClassInd.whole_induction.
