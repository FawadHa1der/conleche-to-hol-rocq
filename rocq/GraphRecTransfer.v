(** Pointwise transport of the actual graph-recursion set. Decoder and
    predecessor/step preservation are needed only on actual decoded nodes;
    no function extensionality or proof equality is assumed. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family GraphRec.
Unset Implicit Arguments.
Module GraphRecTransfer.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Context{R:Type}.
Variables(level:nat)(u:V)(dec dec':V->R->Prop)(pred pred':R->V)
  (bound bound':V->V)(step step':R->V->V).
Hypothesis decode:forall x,x ∈ u->forall d,dec x d<->dec' x d.
Hypothesis predecessors:forall x,x ∈ u->forall d,dec x d->pred d=pred' d.
Hypothesis bounds:forall x,x ∈ u->bound x=bound' x.
Hypothesis steps:forall x,x ∈ u->forall d,dec x d->forall g,step d g=step' d g.
Theorem fibre:forall s x,x ∈ u->
  GraphRecursion.gFibre C M dec pred bound step s x=GraphRecursion.gFibre C M dec' pred' bound' step' s x.
Proof.
  intros s x hx;apply(P.ext H);intro v;rewrite !(GraphRecursion.mem_gFibre C M H);split.
  - intros[hv[d[hd[g[hg he]]]]];split;[rewrite <-bounds by exact hx;exact hv|].
    exists d;split;[apply(decode x hx d);exact hd|exists g;split].
    + rewrite <-(predecessors x hx d hd);exact hg.
    + rewrite <-(steps x hx d hd g);exact he.
  - intros[hv[d[hd[g[hg he]]]]];assert(hd0:dec x d)by(apply(decode x hx d);exact hd).
    split;[rewrite bounds by exact hx;exact hv|].
    exists d;split;[exact hd0|exists g;split].
    + rewrite(predecessors x hx d hd0);exact hg.
    + rewrite(steps x hx d hd0 g);exact he.
Qed.
Theorem operator:
  GraphRecursion.gStep C M level u dec pred bound step=GraphRecursion.gStep C M level u dec' pred' bound' step'.
Proof.
  unfold GraphRecursion.gStep;apply(P.graph_congr H);intros s hs.
  apply(Families.famOf_congr C M H);intros x hx;exact(fibre s x hx).
Qed.
Theorem graph:
  GraphRecursion.gGraph C M level u dec pred bound step=GraphRecursion.gGraph C M level u dec' pred' bound' step'.
Proof. unfold GraphRecursion.gGraph;rewrite operator;reflexivity. Qed.
Theorem value:forall x,
  GraphRecursion.recSel C M(GraphRecursion.gGraph C M level u dec pred bound step)x=
  GraphRecursion.recSel C M(GraphRecursion.gGraph C M level u dec' pred' bound' step')x.
Proof. intro x;rewrite graph;reflexivity. Qed.
End Transfer.
End GraphRecTransfer.
Print Assumptions GraphRecTransfer.graph.
Print Assumptions GraphRecTransfer.value.
