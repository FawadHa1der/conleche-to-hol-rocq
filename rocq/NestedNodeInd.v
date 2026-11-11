(** NestRecCls.lean: the decoded induction interface used by generated
    recursor classes. Its instance is derived from the nested clause kit,
    including true-carrier injection membership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge NestedClause NestedRec.
Unset Implicit Arguments.
Module NestedNodeInd.
Section Interface.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V).
Record Data:Type:={
  count:nat;
  clause:nat->NestedClause.Clause V F;
  frame:nat->F;
  predecessors:NestedRecursion.Decoding V->V;
  injection_mem:forall b c t j fs,b<count->c<NestedClause.width(clause b)->
    P.mem C t(NestedClause.indices(clause b)c)->
    NestedClause.fits(clause b)(frame b)(NestedClause.carrier C M(clause b)(frame b))t c j fs->
    P.mem C(NestedClause.injection(clause b)c j fs)
      (P.app C M(NestedClause.carrier C M(clause b)(frame b)c)t);
  induction:forall Q:V->Prop,
    (forall b c t j fs,b<count->c<NestedClause.width(clause b)->
      P.mem C t(NestedClause.indices(clause b)c)->
      NestedClause.fits(clause b)(frame b)(NestedClause.carrier C M(clause b)(frame b))t c j fs->
      (forall v,P.mem C v(predecessors(NestedRecursion.Build_Decoding V b c t j fs))->Q v)->
      Q(NestedRecursion.tagged C M b c t(NestedClause.injection(clause b)c j fs)))->
    forall b c t x,b<count->c<NestedClause.width(clause b)->P.mem C t(NestedClause.indices(clause b)c)->
      P.mem C x(P.app C M(NestedClause.carrier C M(clause b)(frame b)c)t)->Q(NestedRecursion.tagged C M b c t x)
}.
Definition carrier(data:Data)b:=NestedClause.carrier C M(clause data b)(frame data b).
Context(H:P.Laws C).
Definition from_kit(K:@NestedRecursion.Kit V F C M):Data.
Proof.
  refine{|count:=NestedRecursion.classCount C M K;clause:=NestedRecursion.clause C M K;
    frame:=NestedRecursion.trueFrame C M K;predecessors:=NestedRecursion.predecessors C M K|}.
  - intros b c t j fs hb hc ht fit.
    exact(NestedClause.injection_mem C M(NestedRecursion.clause C M K b)H
      (NestedRecursion.trueFrame C M K b)(NestedRecursion.true_ok C M K b hb)c hc t ht j fs fit).
  - intros Q step b c t x hb hc ht hx;apply(NestedRecursion.induction C M K H Q).
    + intros u member[dec[decoded prior]];destruct dec as[db dc dt dj dfs].
      destruct decoded as[dbound[cbound[index[fitted equal]]]];cbn in dbound,cbound,index,fitted,equal,prior.
      subst u;exact(step db dc dt dj dfs dbound cbound index fitted prior).
    + exact(NestedRecursion.tagged_mem C M K H b c t x hb hc ht hx).
Defined.
End Interface.
End NestedNodeInd.
Print Assumptions NestedNodeInd.from_kit.
