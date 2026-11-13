(** A callee anywhere in an actual constructor's descendant forest is
    strictly deeper. Repeated equal nodes and cached ancestor resets do
    not affect the height rank or require uniqueness of list positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import NestedPosDeriv SourcePosTree SourceNodeOwners SourceNodeCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceVisitDepth.
Lemma descendant_bounded:forall n r,SourcePosTree.height r<=n->forall t,
  In t(SourcePosTree.nodes r)->SourcePosTree.height t<=SourcePosTree.height r.
Proof.
  induction n as[|n ih];intros r bound t inside.
  - pose proof(SourcePosTree.height_positive r);lia.
  - rewrite SourcePosTree.nodes_unfold in inside;destruct inside as[<-|inside];[lia|].
    apply SourcePosTree.in_forest in inside as[child[direct below]].
    pose proof(SourcePosTree.height_child r child direct)as smaller.
    pose proof(ih child ltac:(lia)t below);lia.
Qed.
Theorem descendant:forall r t,In t(SourcePosTree.nodes r)->SourcePosTree.height t<=SourcePosTree.height r.
Proof. intros;exact(descendant_bounded(SourcePosTree.height r)r(Nat.le_refl _)t H). Qed.
Theorem children:forall r t,In t(SourcePosTree.forest(SourcePosTree.children r))->
  SourcePosTree.height t<SourcePosTree.height r.
Proof.
  intros r t inside;apply SourcePosTree.in_forest in inside as[child[direct below]].
  pose proof(SourcePosTree.height_child r child direct);pose proof(descendant child t below);lia.
Qed.
Theorem selected:forall ns t,In t ns->exists b,0<b /\b<=length ns /\SourceNodeOwners.entry ns b=t.
Proof.
  intros ns t inside;apply In_nth_error in inside as[i found].
  assert(bound:i<length ns)by(apply nth_error_Some;rewrite found;discriminate).
  exists(S i);split;[lia|split;[lia|rewrite SourceNodeCoordinates.entry_successor;exact(nth_error_nth _ _ SourcePosTree.defaultTree found)]].
Qed.
Theorem deeper:forall ns caller callee,
  caller<S(length ns)->0<callee->callee<=length ns->
  (caller=0 \/In(SourceNodeOwners.entry ns callee)
    (SourcePosTree.forest(SourcePosTree.children(SourceNodeOwners.entry ns caller))))->
  SourcePosTree.depth ns caller<SourcePosTree.depth ns callee.
Proof.
  intros ns caller callee callerBound positive calleeBound visited.
  destruct caller as[|i];destruct callee as[|j];try lia.
  - apply SourcePosTree.root_shallower;lia.
  - destruct visited as[impossible|inside];[discriminate|].
    pose proof(children _ _ inside)as smaller.
    rewrite !SourceNodeCoordinates.entry_successor in smaller.
    pose proof(SourcePosTree.height_bound ns(nth i ns SourcePosTree.defaultTree)
      ltac:(apply nth_In;lia))as maximum.
    cbn[SourcePosTree.depth];lia.
Qed.
End SourceVisitDepth.
Print Assumptions SourceVisitDepth.deeper.
