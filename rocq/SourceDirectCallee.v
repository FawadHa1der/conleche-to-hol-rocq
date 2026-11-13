(** Choose the actual child position supplied by parent pointers. Equal
    cached trees at other positions do not replace this caller's child. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax NestedPosDeriv SourcePosTree SourceNodeOwners SourceNodeChildOwner SourceVisitDepth.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDirectCallee.
Definition walkOwner ns par caller i:=match caller with
  |0=>0
  |_=>if i<?length(SourcePosTree.ancestor(SourceNodeOwners.entry ns caller))
    then SourceNodeOwners.owner ns par caller i else caller end.
Definition Owners ns par b owner prog:=
  SourcePosTree.ancestor(SourceNodeOwners.entry ns b)=prog->prog<>[]->
  forall i,i<length prog->owner i=SourceNodeOwners.owner ns par b i.
Theorem checked:forall ns par,SourceNodeOwners.ParentPtrs ns par->forall caller t prog owner,
  caller<S(length ns)->In t ns->SourcePosTree.occurrence t=prog->
  (caller=0 \/In t(SourcePosTree.children(SourceNodeOwners.entry ns caller)))->
  (caller=0->prog=[])->
  (0<caller->forall i,owner i=walkOwner ns par caller i)->
  exists b,0<b /\b<=length ns /\SourceNodeOwners.entry ns b=t /\
    SourcePosTree.depth ns caller<SourcePosTree.depth ns b /\Owners ns par b owner prog.
Proof.
  intros ns par parents caller t prog owner callerBound inside occurrence direct root owners.
  destruct direct as[zero|child].
  - subst caller;destruct(SourceVisitDepth.selected ns t inside)as[b[positive[bounded entry]]].
    exists b;split;[exact positive|split;[exact bounded|split;[exact entry|split]]].
    + apply(SourceVisitDepth.deeper ns 0 b callerBound positive bounded);left;reflexivity.
    + intros ancestor nonempty;exfalso;apply nonempty;apply root;reflexivity.
  - destruct caller as[|caller].
    + destruct(SourceVisitDepth.selected ns t inside)as[b[positive[bounded entry]]].
      exists b;split;[exact positive|split;[exact bounded|split;[exact entry|split]]].
      * apply(SourceVisitDepth.deeper ns 0 b callerBound positive bounded);left;reflexivity.
      * intros ancestor nonempty;exfalso;apply nonempty;apply root;reflexivity.
    + destruct(proj2 parents(S caller)ltac:(lia)ltac:(lia)t child)as[b[positive[bounded[entry parent]]]].
      exists b;split;[exact positive|split;[exact bounded|split;[exact entry|split]]].
      * apply(SourceVisitDepth.deeper ns(S caller)b callerBound positive bounded);rewrite entry;right;apply SourcePosTree.root_in;exact child.
      * intros ancestor nonempty i bound.
        assert(occurs:SourcePosTree.occurrence(SourceNodeOwners.entry ns b)<>[])by(rewrite entry,occurrence;exact nonempty).
        destruct(proj1 parents b positive bounded occurs)as[parentPositive[earlier member]].
        rewrite parent in earlier;rewrite(SourceNodeChildOwner.owner ns par(S caller)b parent earlier).
        exact(owners ltac:(lia)i).
Qed.
End SourceDirectCallee.
Print Assumptions SourceDirectCallee.checked.
