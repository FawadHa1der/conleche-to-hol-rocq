(** TargetNestKit.lean: assemble nested class induction from recorded
    LFP clauses. Clause validity is constructed, while the three run
    properties (fitting-spine transfer, calls and true-frame admission)
    remain explicit until derived from the accepted generated recursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Tuple Access
  StoredLfpDatum StoredNestedClause NestedClause NestedRec.
Unset Implicit Arguments.
Module StoredNestKit.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(cval:Name->(Name->nat)->V)(count:nat)(datum:nat->StoredLfpDatum.Data V).
Variables(psi:nat->Name->nat)(frame:nat->nat->V)(depth:nat->nat)(bound:nat).
Hypothesis depths:forall b,b<count->depth b<bound.
Variables(admissible:nat->(nat->nat->V->V->Prop)->(nat->V)->Prop)
  (predecessors:NestedRecursion.Decoding V->V).
Hypothesis stored:forall b,b<count->StoredLfpDatum.Clause C M H(datum b)cval.
Hypothesis admitted:forall b,b<count->forall G rho,admissible b G rho->
  StoredLfpDatum.ParameterSat C M H(datum b)(psi b)rho /\
  forall c,c<StoredLfpDatum.width(datum b)->
    StoredLfpDatum.indices C M H(datum b)(psi b)rho c=
      StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)c.
Let clause b:=StoredNestedClause.clause C M H(datum b)(psi b)
  (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)).
Hypothesis transfer:forall b,b<count->forall G,
  (forall b' c t y,G b' c t y->
    P.mem C y(P.app C M(NestedClause.carrier C M(clause b')(frame b')c)t))->
  forall rho,admissible b G rho->forall Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y->
  Tuples.TupleLe C M(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y
    (StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))->
  forall t c j fs,c<StoredLfpDatum.width(datum b)->StoredLfpDatum.Fits C M H(datum b)(psi b)rho Y t c j fs->
    StoredLfpDatum.Fits C M H(datum b)(psi b)(frame b)
      (StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))t c j fs.
Hypothesis calls:forall b,b<count->forall G rho,admissible b G rho->forall Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y->
  forall c t j fs,c<StoredLfpDatum.width(datum b)->
  P.mem C t(StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)c)->
  StoredLfpDatum.Fits C M H(datum b)(psi b)rho Y t c j fs->
  forall u,P.mem C u(predecessors(NestedRecursion.Build_Decoding V b c t j fs))->
  exists b' c' t' y,b'<count /\c'<StoredLfpDatum.width(datum b') /\
    P.mem C t'(StoredLfpDatum.indices C M H(datum b')(psi b')(frame b')c') /\
    u=NestedRecursion.tagged C M b' c' t' y /\
    ((b'=b /\P.mem C y(P.app C M(Y c')t')) \/G b' c' t' y \/
      (depth b<depth b' /\exists rho',
        admissible b'(NestedRecursion.addOwn C M G b(StoredLfpDatum.width(datum b))
          (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y)rho' /\
        P.mem C y(P.app C M(NestedClause.carrier C M(clause b')rho' c')t'))).
Hypothesis top:forall b,b<count->forall G,
  (forall b' c t y,b'<count->depth b'<depth b->c<StoredLfpDatum.width(datum b')->
    P.mem C t(StoredLfpDatum.indices C M H(datum b')(psi b')(frame b')c)->
    P.mem C y(P.app C M(StoredLfpDatum.carrier C M H(datum b')(psi b')(frame b')c)t)->G b' c t y)->
  admissible b G(frame b).
Definition kit:@NestedRecursion.Kit V(nat->V)C M.
Proof.
  refine({|NestedRecursion.classCount:=count;NestedRecursion.clause:=clause;
    NestedRecursion.trueFrame:=frame;NestedRecursion.depth:=depth;NestedRecursion.depthBound:=bound;
    NestedRecursion.depths:=depths;NestedRecursion.admissible:=admissible;
    NestedRecursion.predecessors:=predecessors|}).
  - intros b hb G rho hr;destruct(admitted b hb G rho hr)as[sat indices].
    exact(StoredNestedClause.valid C M H(datum b)cval(stored b hb)TupleExt TreeMeta
      (psi b)rho _ sat indices).
  - intros b hb G hg rho hr Y hy le t c j fs hc hf.
    exact(transfer b hb G hg rho hr Y hy le t c j fs hc hf).
  - exact calls.
  - intros b hb G hg;apply(top b hb G);exact hg.
Defined.
End Construction.
End StoredNestKit.
Print Assumptions StoredNestKit.kit.
