(** Pointwise congruence of the generated class graph, using only
    bounded class data and the actual predecessor predicate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge UnionRec NestedClassInd NestedNodeCalls
  GraphRec GraphRecTransfer.
Unset Implicit Arguments.
Module GeneratedClassGraphTransfer.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(count:nat)(constructors:nat->nat)(indices indices' carrier carrier':nat->V)
  (injection injection':nat->nat->list V->V)(fits fits':nat->V->nat->list V->Prop)
  (calls calls':nat->nat->list V->V->Prop).
Hypothesis index_equal:forall c,c<count->indices c=indices' c.
Hypothesis carrier_equal:forall c,c<count->carrier c=carrier' c.
Hypothesis injection_equal:forall c,c<count->forall j fs,injection c j fs=injection' c j fs.
Hypothesis fitted:forall c,c<count->forall t j fs,fits c t j fs<->fits' c t j fs.
Hypothesis called:forall c j fs u,calls c j fs u<->calls' c j fs u.
Theorem universe:UnionRecursion.unionSet C M count indices carrier=
  UnionRecursion.unionSet C M count indices' carrier'.
Proof.
  apply(P.ext H);intro z;rewrite !(UnionRecursion.mem_unionSet C M H);split;intros[c[cb[t[index[x[member value]]]]]];
    exists c;split;[exact cb| |exact cb|];exists t;split;
    [rewrite <-index_equal by exact cb;exact index| |rewrite index_equal by exact cb;exact index|];
    exists x;split;[rewrite <-carrier_equal by exact cb;exact member|exact value|rewrite carrier_equal by exact cb;exact member|exact value].
Qed.
Theorem decoding:forall u e,
  NestedClassInd.Decoded C M count constructors indices injection fits u e<->
  NestedClassInd.Decoded C M count constructors indices' injection' fits' u e.
Proof.
  intros u[c[j fs]];unfold NestedClassInd.Decoded;cbn[fst snd];split;intros[cb[jb[t[index[fit value]]]]];
    split;[exact cb| |exact cb|];split;[exact jb| |exact jb|];exists t;split;
    [rewrite <-index_equal by exact cb;exact index| |rewrite index_equal by exact cb;exact index|];split.
  - exact(proj1(fitted c cb t j fs)fit).
  - rewrite <-injection_equal by exact cb;exact value.
  - exact(proj2(fitted c cb t j fs)fit).
  - rewrite injection_equal by exact cb;exact value.
Qed.
Theorem predecessors:forall e,NestedNodeCalls.classPredecessors C M count indices carrier calls e=
  NestedNodeCalls.classPredecessors C M count indices' carrier' calls' e.
Proof.
  intro e;apply(P.ext H);intro u;unfold NestedNodeCalls.classPredecessors.
  rewrite !(P.mem_sep M H),universe,called;reflexivity.
Qed.
Variables(level:nat)(bound bound':V->V)(step step':nat*(nat*list V)->V->V).
Hypothesis bounds:forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->bound u=bound' u.
Hypothesis steps:forall u,P.mem C u(UnionRecursion.unionSet C M count indices carrier)->forall e,
  NestedClassInd.Decoded C M count constructors indices injection fits u e->forall g,step e g=step' e g.
Theorem recursor:forall u,
  GraphRecursion.recSel C M(GraphRecursion.gGraph C M level(UnionRecursion.unionSet C M count indices carrier)
    (NestedClassInd.Decoded C M count constructors indices injection fits)
    (NestedNodeCalls.classPredecessors C M count indices carrier calls)bound step)u=
  GraphRecursion.recSel C M(GraphRecursion.gGraph C M level(UnionRecursion.unionSet C M count indices' carrier')
    (NestedClassInd.Decoded C M count constructors indices' injection' fits')
    (NestedNodeCalls.classPredecessors C M count indices' carrier' calls')bound' step')u.
Proof.
  intro u;rewrite <-universe;apply(GraphRecTransfer.value C M H).
  - intros;apply decoding.
  - intros;apply predecessors.
  - exact bounds.
  - exact steps.
Qed.
End Transfer.
End GeneratedClassGraphTransfer.
Print Assumptions GeneratedClassGraphTransfer.recursor.
