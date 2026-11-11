(** The actual source forest has occurrence-specific parent pointers.
    They are computed by preorder annotation, with no choice of parents
    or uniqueness assumption on repeated node syntax. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax NestedPosDeriv SourcePosTree SourceNodeChildren SourceNodeOwners
  SourceNodeEnumeration SourceNodeEnumerationFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeParents.
Import NestedPositivity SourceNodeEnumeration SourceNodeEnumerationFacts.
Definition entries roots:=annF 0 0 roots.
Definition pointers roots b:=snd(nth(b-1)(entries roots)(SourcePosTree.defaultTree,0)).
Lemma count:forall roots,length(entries roots)=length(SourcePosTree.forest roots).
Proof. intros;rewrite <-(SourceNodeEnumeration.forest 0 0 roots),length_map;reflexivity. Qed.
Lemma entry:forall roots b,0<b->b<=length(SourcePosTree.forest roots)->
  nth_error(entries roots)(b-1)=Some(SourceNodeOwners.entry(SourcePosTree.forest roots)b,pointers roots b).
Proof.
  intros roots b positive bound.
  assert(index:b-1<length(entries roots))by(rewrite count;lia).
  pose proof(nth_error_nth'(entries roots)(SourcePosTree.defaultTree,0)index)as found.
  assert(first:SourceNodeOwners.entry(SourcePosTree.forest roots)b=
    fst(nth(b-1)(entries roots)(SourcePosTree.defaultTree,0))).
  { unfold SourceNodeOwners.entry;rewrite <-(SourceNodeEnumeration.forest 0 0 roots).
    exact(map_nth fst(entries roots)(SourcePosTree.defaultTree,0)(b-1)). }
  rewrite first;unfold pointers;destruct(nth(b-1)(entries roots)(SourcePosTree.defaultTree,0));exact found.
Qed.
Theorem checked:forall roots,Forall(fun t=>SourcePosTree.occurrence t=[])roots->
  SourceNodeOwners.ParentPtrs(SourcePosTree.forest roots)(pointers roots).
Proof.
  intros roots empty;destruct(SourceNodeEnumerationFacts.forest roots 0 0)as[parents children].
  fold(entries roots)in parents,children;split.
  - intros b positive bound nonempty.
    destruct(parents(b-1)_ _(entry roots b positive bound))as[[zero root]|[lower[upper[e[found child]]]]].
    + exfalso;apply nonempty;exact(proj1(Forall_forall _ _)empty _ root).
    + cbn[Nat.add]in lower,upper;split;[exact lower|split;[lia|]].
      replace(pointers roots b-1-0)with(pointers roots b-1)in found by lia.
      rewrite(entry roots(pointers roots b)lower ltac:(lia))in found;inversion found;subst e;exact child.
  - intros b positive bound child inside.
    destruct(children(b-1)_ _(entry roots b positive bound)child inside)as[q found].
    replace(0+(b-1)+1)with b in found by lia.
    pose proof(entry_bound _ _ _ _ found)as size;rewrite count in size.
    exists(S q);split;[lia|split;[lia|]].
    pose proof(entry roots(S q)ltac:(lia)ltac:(lia))as actual.
    replace(S q-1)with q in actual by lia;rewrite found in actual;inversion actual;split;reflexivity.
Qed.
Theorem derived:forall ops env ctx j roots,NestedPositivity.PosD ops env ctx j roots->SourceNodeChildren.stack ctx j=[]->
  SourceNodeOwners.ParentPtrs(SourcePosTree.forest roots)(pointers roots).
Proof.
  intros ops env ctx j roots deriv empty;apply checked.
  pose proof(SourceNodeChildren.roots ops env ctx j roots deriv)as same;rewrite empty in same;exact same.
Qed.
End SourceNodeParents.
Print Assumptions SourceNodeParents.derived.
