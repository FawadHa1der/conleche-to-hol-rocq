(** The full source walk records each child's actual occurrence stack.
    A cached node's children extend its root ancestor, rather than its
    occurrence stack. Nonroot forest entries have real parent nodes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree SourceNodeRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeChildren.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition stack ctx j:=match j with
  |field prog _ _ _ _ _|tele prog _ _ _ _ _ _ _|ctors prog _ _ _ _ _ _=>prog
  |frame prog us ds grp=>rev(grpNews us ds(hiAt ctx(length prog))grp)++prog
  |seed _=>[] end.
Theorem roots:forall ops env ctx j trees,PosD ops env ctx j trees->
  Forall(fun t=>SourcePosTree.occurrence t=stack ctx j)trees.
Proof.
  intros ops env ctx j trees deriv;induction deriv;cbn[stack]in *.
  - constructor.
  - exact IHderiv.
  - constructor.
  - constructor.
  - constructor;[reflexivity|constructor].
  - constructor;[reflexivity|constructor].
  - exact IHderiv.
  - constructor.
  - apply Forall_app;split;assumption.
  - constructor.
  - apply Forall_app;split;assumption.
  - constructor;[reflexivity|constructor].
Qed.
Definition Children ctx t:=Forall(fun child=>SourcePosTree.occurrence child=
  rev(grpNews(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))
    (hiAt ctx(length(SourcePosTree.ancestor t)))(SourcePosTree.group t))++SourcePosTree.ancestor t)
  (SourcePosTree.children t).
Theorem checked:forall ops env ctx t,SourceNodeRuns.Runs ops env ctx t->Children ctx t.
Proof. intros ops env ctx t[run rest];exact(roots ops env ctx _ _ run). Qed.
Theorem forest:forall ops env ctx j trees,PosD ops env ctx j trees->
  Forall(Children ctx)(SourcePosTree.forest trees).
Proof.
  intros ops env ctx j trees deriv;apply Forall_forall;intros t inside;apply(checked ops env ctx t).
  exact(proj1(Forall_forall _ _)(SourceNodeRuns.derived ops env ctx j trees deriv)t inside).
Qed.
Lemma parent_bounded:forall n r,SourcePosTree.height r<=n->forall t,In t(SourcePosTree.nodes r)->
  t=r\/exists p,In p(SourcePosTree.nodes r)/\In t(SourcePosTree.children p).
Proof.
  induction n as[|n IH];intros r bound t inside.
  - pose proof(SourcePosTree.height_positive r);lia.
  - rewrite SourcePosTree.nodes_unfold in inside;destruct inside as[<-|inside];[left;reflexivity|].
    apply SourcePosTree.in_forest in inside as[k[child inside]].
    destruct(IH k ltac:(pose proof(SourcePosTree.height_child r k child);lia)t inside)as[->|[p[parent kid]]].
    + right;exists r;split;[rewrite SourcePosTree.nodes_unfold;left;reflexivity|exact child].
    + right;exists p;split;[|exact kid].
      rewrite SourcePosTree.nodes_unfold;right;apply SourcePosTree.in_forest;exists k;split;assumption.
Qed.
Theorem parent:forall trees,Forall(fun t=>SourcePosTree.occurrence t=[])trees->
  forall t,In t(SourcePosTree.forest trees)->SourcePosTree.occurrence t<>[]->
  exists p,In p(SourcePosTree.forest trees)/\In t(SourcePosTree.children p).
Proof.
  intros trees roots t inside nonempty;apply SourcePosTree.in_forest in inside as[r[root inside]].
  destruct(parent_bounded(SourcePosTree.height r)r(Nat.le_refl _)t inside)as[->|[p[inside' child]]].
  - exfalso;apply nonempty;exact(proj1(Forall_forall _ _)roots r root).
  - exists p;split;[apply SourcePosTree.in_forest;exists r;split;assumption|exact child].
Qed.
Theorem derived_parent:forall ops env ctx j trees,PosD ops env ctx j trees->stack ctx j=[]->
  forall t,In t(SourcePosTree.forest trees)->SourcePosTree.occurrence t<>[]->
  exists p,In p(SourcePosTree.forest trees)/\In t(SourcePosTree.children p).
Proof.
  intros ops env ctx j trees deriv empty;apply parent.
  pose proof(roots ops env ctx j trees deriv)as same;rewrite empty in same;exact same.
Qed.
End SourceNodeChildren.
Print Assumptions SourceNodeChildren.forest.
Print Assumptions SourceNodeChildren.derived_parent.
