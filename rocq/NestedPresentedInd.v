(** TargetNodePres.tgtClassInd_of_pres: derive whole recursor-class
    induction from node presentation and landing. The predecessor set
    is the actual call predicate restricted to the recursor's universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge UnionRec NestedClause NestedRec
  NestedNodeInd NestedClassInd NestedNodeCalls.
Unset Implicit Arguments.
Module NestedPresentedInd.
Section Presentation.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable base:@NestedRecursion.Kit V F C M.
Variables(count:nat)(selected:nat->Prop)(related:nat->nat->Prop)(component:nat->nat->nat)
  (constructors:nat->nat)(indices carrier:nat->V)(injection:nat->nat->list V->V)
  (fits:nat->V->nat->list V->Prop)(call:nat->nat->list V->V->Prop).
Hypothesis covered:forall c,c<count->selected c->exists b,related c b.
Hypothesis node_bound:forall c b,c<count->related c b->b<NestedRecursion.classCount C M base.
Hypothesis member_bound:forall c b,c<count->related c b->
  component c b<NestedClause.width(NestedRecursion.clause C M base b).
Hypothesis index_equal:forall c b,c<count->related c b->
  indices c=NestedClause.indices(NestedRecursion.clause C M base b)(component c b).
Hypothesis carrier_equal:forall c b,c<count->related c b->
  carrier c=NestedRecursion.trueCarrier C M base b(component c b).
Hypothesis injection_equal:forall c b,c<count->related c b->forall j fs,
  injection c j fs=NestedClause.injection(NestedRecursion.clause C M base b)(component c b)j fs.
Hypothesis constructor_bound:forall c b,c<count->related c b->forall t j fs,
  NestedClause.fits(NestedRecursion.clause C M base b)(NestedRecursion.trueFrame C M base b)
    (NestedRecursion.trueCarrier C M base b)t(component c b)j fs->j<constructors c.
Hypothesis fitted:forall c b,c<count->related c b->forall t j fs,
  NestedClause.fits(NestedRecursion.clause C M base b)(NestedRecursion.trueFrame C M base b)
    (NestedRecursion.trueCarrier C M base b)t(component c b)j fs->fits c t j fs.
Hypothesis landing:forall c b,c<count->related c b->forall t j fs,
  P.mem C t(NestedClause.indices(NestedRecursion.clause C M base b)(component c b))->
  NestedClause.fits(NestedRecursion.clause C M base b)(NestedRecursion.trueFrame C M base b)
    (NestedRecursion.trueCarrier C M base b)t(component c b)j fs->
  forall c' t' y,c'<count->P.mem C t'(indices c')->P.mem C y(P.app C M(carrier c')t')->
  call c j fs(UnionRecursion.tagged C M c' t' y)->exists b',related c' b' /\
    NestedNodeCalls.Lands C M base b(component c b)t j fs b'(component c' b')t' y.
Hypothesis unguarded:forall c,c<count->~selected c->indices c=P.empty C M.
Definition predecessors:=NestedNodeCalls.classPredecessors C M count indices carrier call.
Definition Decoded:=NestedClassInd.Decoded C M count constructors indices injection fits.
Definition kit:=NestedNodeCalls.kit C M H base count related component indices carrier call
  node_bound member_bound index_equal.
Definition nodes:=NestedNodeInd.from_kit C M H kit.
Theorem induction:forall Q:V->Prop,
  (forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->
    (exists e,Decoded u e /\forall v,P.mem C v(predecessors e)->Q v)->Q u)->
  forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->Q u.
Proof.
  exact(NestedClassInd.whole_induction C M H nodes count selected related component
    constructors indices carrier injection fits predecessors covered node_bound member_bound
    index_equal carrier_equal injection_equal constructor_bound fitted
    (NestedNodeCalls.calls C M H base count related component indices carrier call
      node_bound member_bound index_equal carrier_equal landing)unguarded).
Qed.
Theorem decoding_cover:forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->
  exists e,Decoded u e.
Proof.
  apply(induction(fun u=>exists e,Decoded u e)).
  intros u hu[e[decoded prior]];exists e;exact decoded.
Qed.
End Presentation.
End NestedPresentedInd.
Print Assumptions NestedPresentedInd.induction.
