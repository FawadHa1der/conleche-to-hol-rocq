(** Every annotated preorder occurrence has its actual earlier parent,
    and every child has an occurrence with that exact parent position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax NestedPosDeriv SourcePosTree SourceNodeEnumeration.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeEnumerationFacts.
Import NestedPositivity SourceNodeEnumeration.
Lemma entry_bound:forall A(xs:list A)i x,nth_error xs i=Some x->i<length xs.
Proof. intros;apply nth_error_Some;rewrite H;discriminate. Qed.
Lemma parents_append:forall par off roots roots' xs ys,
  ParentOk par off roots xs->ParentOk par(off+length xs)roots' ys->ParentOk par off(roots++roots')(xs++ys).
Proof.
  intros par off roots roots' xs ys left right q u p found.
  destruct(q<?length xs)eqn:side.
  - apply Nat.ltb_lt in side;rewrite nth_error_app1 in found by exact side.
    destruct(left q u p found)as[[same root]|[lower[upper[e[entry child]]]]].
    + left;split;[exact same|apply in_app_iff;left;exact root].
    + right;split;[exact lower|split;[exact upper|exists e;split;[|exact child]]].
      rewrite nth_error_app1;[exact entry|exact(entry_bound _ _ _ _ entry)].
  - apply Nat.ltb_ge in side;rewrite nth_error_app2 in found by exact side.
    destruct(right(q-length xs)u p found)as[[same root]|[lower[upper[e[entry child]]]]].
    + left;split;[exact same|apply in_app_iff;right;exact root].
    + right;split;[lia|split;[lia|exists e;split;[|exact child]]].
      rewrite nth_error_app2 by lia.
      replace(p-1-off-length xs)with(p-1-(off+length xs))by lia;exact entry.
Qed.
Lemma children_append:forall off xs ys,ChildrenOk off xs->ChildrenOk(off+length xs)ys->ChildrenOk off(xs++ys).
Proof.
  intros off xs ys left right q u p found child inside;destruct(q<?length xs)eqn:side.
  - apply Nat.ltb_lt in side;rewrite nth_error_app1 in found by exact side.
    destruct(left q u p found child inside)as[q' entry].
    exists q';rewrite nth_error_app1;[exact entry|exact(entry_bound _ _ _ _ entry)].
  - apply Nat.ltb_ge in side;rewrite nth_error_app2 in found by exact side.
    destruct(right(q-length xs)u p found child inside)as[q' entry].
    exists(length xs+q');rewrite nth_error_app2 by lia.
    replace(length xs+q'-length xs)with q' by lia.
    replace(off+q+1)with(off+length xs+(q-length xs)+1)by lia;exact entry.
Qed.
Lemma tree:forall t par off,
  ParentOk(S off)(S off)(SourcePosTree.children t)(annF(S off)(S off)(SourcePosTree.children t))->
  ChildrenOk(S off)(annF(S off)(S off)(SourcePosTree.children t))->
  ParentOk par off[t](ann t par off)/\ChildrenOk off(ann t par off).
Proof.
  intros t par off parents children;rewrite ann_unfold;split.
  - intros[|q]u p found;cbn[nth_error]in found.
    + inversion found;subst;left;split;[reflexivity|left;reflexivity].
    + destruct(parents q u p found)as[[same root]|[lower[upper[e[entry child]]]]].
      * subst p;right;split;[lia|split;[lia|exists(t,par);split;[|exact root]]].
        replace(S off-1-off)with 0 by lia;reflexivity.
      * right;split;[lia|split;[lia|exists e;split;[|exact child]]].
        replace(p-1-off)with(S(p-1-S off))by lia;exact entry.
  - intros[|q]u p found child inside;cbn[nth_error]in found.
    + inversion found;subst u p.
      destruct(root(SourcePosTree.children t)(S off)(S off)child inside)as[q' entry].
      exists(S q');cbn[nth_error];replace(off+0+1)with(S off)by lia;exact entry.
    + destruct(children q u p found child inside)as[q' entry].
      exists(S q');cbn[nth_error];replace(off+S q+1)with(S off+q+1)by lia;exact entry.
Qed.
Lemma forests:forall n,
  (forall t,SourcePosTree.height t<=n->forall par off,ParentOk par off[t](ann t par off)/\ChildrenOk off(ann t par off))->
  forall ts,Forall(fun t=>SourcePosTree.height t<=n)ts->forall par off,
    ParentOk par off ts(annF par off ts)/\ChildrenOk off(annF par off ts).
Proof.
  intros n trees ts;induction ts as[|t ts IH];intros bounded par off.
  - split;intros q u p found;destruct q;discriminate.
  - inversion bounded;subst.
    destruct(trees t H1 par off)as[parents children].
    destruct(IH H2 par(off+length(SourcePosTree.nodes t)))as[rest restchildren].
    cbn[annF];split.
    + change(ParentOk par off([t]++ts)(ann t par off++annF par(off+length(SourcePosTree.nodes t))ts)).
      apply parents_append;[exact parents|rewrite size;exact rest].
    + apply children_append;[exact children|rewrite size;exact restchildren].
Qed.
Theorem bounded:forall n t,SourcePosTree.height t<=n->forall par off,
  ParentOk par off[t](ann t par off)/\ChildrenOk off(ann t par off).
Proof.
  induction n as[|n IH];intros t bound par off;[pose proof(SourcePosTree.height_positive t);lia|].
  assert(children:Forall(fun u=>SourcePosTree.height u<=n)(SourcePosTree.children t)).
  { apply Forall_forall;intros u inside;pose proof(SourcePosTree.height_child t u inside);lia. }
  destruct(forests n IH(SourcePosTree.children t)children(S off)(S off))as[parents kids].
  exact(tree t par off parents kids).
Qed.
Theorem forest:forall ts par off,ParentOk par off ts(annF par off ts)/\ChildrenOk off(annF par off ts).
Proof.
  intros ts par off;apply(forests(fold_right Nat.max 0(map SourcePosTree.height ts))(bounded _)).
  apply Forall_forall;intros t inside;apply SourcePosTree.max_member;apply in_map;exact inside.
Qed.
End SourceNodeEnumerationFacts.
Print Assumptions SourceNodeEnumerationFacts.forest.
