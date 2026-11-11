(** TargetNodePres.lean: construct the node predecessor set from the
    recursor's actual call predicate and related callee nodes. The base
    kit supplies clause validity, frame transfer and admission; its old
    predecessor set is unused. Call landing is required at every
    admissible frame, as in the source presentation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple UnionRec NestedClause NestedRec.
Unset Implicit Arguments.
Module NestedNodeCalls.
Section Calls.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable base:@NestedRecursion.Kit V F C M.
Variables(count:nat)(related:nat->nat->Prop)(component:nat->nat->nat)
  (indices carrier:nat->V)(call:nat->nat->list V->V->Prop).
Hypothesis node_bound:forall c b,c<count->related c b->b<NestedRecursion.classCount C M base.
Hypothesis member_bound:forall c b,c<count->related c b->
  component c b<NestedClause.width(NestedRecursion.clause C M base b).
Hypothesis index_equal:forall c b,c<count->related c b->
  indices c=NestedClause.indices(NestedRecursion.clause C M base b)(component c b).
Hypothesis carrier_equal:forall c b,c<count->related c b->
  carrier c=NestedRecursion.trueCarrier C M base b(component c b).
Definition Lands(b m:nat)(t:V)(j:nat)(fs:list V)(b' m':nat)(t' y:V):Prop:=
  forall G rho,NestedRecursion.admissible C M base b G rho->forall Y,
  Tuples.InTupleSpace C M(NestedClause.level(NestedRecursion.clause C M base b))
    (NestedClause.width(NestedRecursion.clause C M base b))
    (NestedClause.indices(NestedRecursion.clause C M base b))Y->
  NestedClause.fits(NestedRecursion.clause C M base b)rho Y t m j fs->
  (b'=b /\P.mem C y(P.app C M(Y m')t')) \/G b' m' t' y \/
    (NestedRecursion.depth C M base b<NestedRecursion.depth C M base b' /\
      b'<NestedRecursion.classCount C M base /\exists rho',
      NestedRecursion.admissible C M base b'
        (NestedRecursion.addOwn C M G b(NestedClause.width(NestedRecursion.clause C M base b))
          (NestedClause.indices(NestedRecursion.clause C M base b))Y)rho' /\
      P.mem C y(P.app C M(NestedClause.carrier C M(NestedRecursion.clause C M base b')rho' m')t')).
Definition predecessors(e:NestedRecursion.Decoding V):V:=
  P.sep C M(NestedRecursion.universe C M base)(fun u=>
  exists c,c<count /\related c(NestedRecursion.decClass e) /\
    component c(NestedRecursion.decClass e)=NestedRecursion.decMember e /\
    P.mem C(NestedRecursion.decIndex e)
      (NestedClause.indices(NestedRecursion.clause C M base(NestedRecursion.decClass e))(NestedRecursion.decMember e)) /\
    NestedClause.fits(NestedRecursion.clause C M base(NestedRecursion.decClass e))
      (NestedRecursion.trueFrame C M base(NestedRecursion.decClass e))
      (NestedRecursion.trueCarrier C M base(NestedRecursion.decClass e))
      (NestedRecursion.decIndex e)(NestedRecursion.decMember e)(NestedRecursion.decCtor e)(NestedRecursion.decFields e) /\
    exists c' t' y b',c'<count /\related c' b' /\P.mem C t'(indices c') /\
      P.mem C y(P.app C M(carrier c')t') /\
      call c(NestedRecursion.decCtor e)(NestedRecursion.decFields e)(UnionRecursion.tagged C M c' t' y) /\
      Lands(NestedRecursion.decClass e)(NestedRecursion.decMember e)(NestedRecursion.decIndex e)
        (NestedRecursion.decCtor e)(NestedRecursion.decFields e)b'(component c' b')t' y /\
      u=NestedRecursion.tagged C M b'(component c' b')t' y).
Definition kit:@NestedRecursion.Kit V F C M.
Proof.
  refine{|NestedRecursion.classCount:=NestedRecursion.classCount C M base;
    NestedRecursion.clause:=NestedRecursion.clause C M base;
    NestedRecursion.trueFrame:=NestedRecursion.trueFrame C M base;
    NestedRecursion.depth:=NestedRecursion.depth C M base;
    NestedRecursion.depthBound:=NestedRecursion.depthBound C M base;
    NestedRecursion.depths:=NestedRecursion.depths C M base;
    NestedRecursion.admissible:=NestedRecursion.admissible C M base;
    NestedRecursion.predecessors:=predecessors;
    NestedRecursion.clause_ok:=NestedRecursion.clause_ok C M base;
    NestedRecursion.transfer:=NestedRecursion.transfer C M base;
    NestedRecursion.top:=NestedRecursion.top C M base|}.
  intros b hb G rho admitted Y hy m t j fs hm ht fit u hu.
  apply(P.mem_sep M H)in hu as[_[c[hc[rel[member[index[fitted[c'[t'[y[b'[hc'[rel'[ht'[hy'[called[lands equal]]]]]]]]]]]]]]]]].
  cbn in member,index,fitted,called,lands,equal.
  exists b',(component c' b'),t',y;split;[exact(node_bound c' b' hc' rel')|].
  split;[exact(member_bound c' b' hc' rel')|].
  split;[rewrite <-(index_equal c' b' hc' rel');exact ht'|].
  split;[exact equal|].
  destruct(lands G rho admitted Y hy fit)as[own|[outer|[deeper[bound rest]]]];
    [left;exact own|right;left;exact outer|right;right;split;assumption].
Defined.
Definition classPredecessors(e:nat*(nat*list V)):=
  P.sep C M(UnionRecursion.unionSet C M count indices carrier)
    (call(fst e)(fst(snd e))(snd(snd e))).
Hypothesis landing:forall c b,c<count->related c b->forall t j fs,
  P.mem C t(NestedClause.indices(NestedRecursion.clause C M base b)(component c b))->
  NestedClause.fits(NestedRecursion.clause C M base b)(NestedRecursion.trueFrame C M base b)
    (NestedRecursion.trueCarrier C M base b)t(component c b)j fs->
  forall c' t' y,c'<count->P.mem C t'(indices c')->P.mem C y(P.app C M(carrier c')t')->
  call c j fs(UnionRecursion.tagged C M c' t' y)->
  exists b',related c' b' /\Lands b(component c b)t j fs b'(component c' b')t' y.
Theorem calls:forall c b,c<count->related c b->forall t j fs,
  P.mem C t(NestedClause.indices(NestedRecursion.clause C M base b)(component c b))->
  NestedClause.fits(NestedRecursion.clause C M base b)(NestedRecursion.trueFrame C M base b)
    (NestedRecursion.trueCarrier C M base b)t(component c b)j fs->
  forall v,P.mem C v(classPredecessors(c,(j,fs)))->exists c' t' y,c'<count /\
    v=UnionRecursion.tagged C M c' t' y /\exists b',related c' b' /\
    P.mem C(NestedRecursion.tagged C M b'(component c' b')t' y)
      (predecessors(NestedRecursion.Build_Decoding V b(component c b)t j fs)).
Proof.
  intros c b hc rel t j fs ht fit v hv;apply(P.mem_sep M H)in hv as[hv called].
  apply(UnionRecursion.mem_unionSet C M H)in hv as[c'[hc'[t'[ht'[y[hy' equal]]]]]].
  subst v;cbn in called;destruct(landing c b hc rel t j fs ht fit c' t' y hc' ht' hy' called)
    as[b'[rel' lands]].
  exists c',t',y;split;[exact hc'|split;[reflexivity|exists b';split;[exact rel'|]]].
  apply(P.mem_sep M H);split.
  - apply(NestedRecursion.tagged_mem C M base H b'(component c' b')t' y
      (node_bound c' b' hc' rel')(member_bound c' b' hc' rel')).
    + rewrite <-(index_equal c' b' hc' rel');exact ht'.
    + rewrite <-(carrier_equal c' b' hc' rel');exact hy'.
  - exists c;cbn;split;[exact hc|split;[exact rel|split;[reflexivity|]]].
    split;[exact ht|split;[exact fit|exists c',t',y,b']].
    split;[exact hc'|split;[exact rel'|split;[exact ht'|split;[exact hy'|]]]].
    split;[exact called|split;[exact lands|reflexivity]].
Qed.
End Calls.
End NestedNodeCalls.
Print Assumptions NestedNodeCalls.kit.
Print Assumptions NestedNodeCalls.calls.
