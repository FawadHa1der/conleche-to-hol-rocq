(** Every actual listed node selects its recorded mutual group through
    the same deterministic lookup as source recursor classes. This
    removes the existential choice of a stored family from node data. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockPositivity NestedPosDeriv
  StoredLfpDatum StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates StoredDerivedGroup StoredFamilySelection
  SourcePosTree SourceNodeRuns SourceNodeList.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCanonicalNodeGroup.
Import BlockPositivity NestedPositivity.
Lemma same_names:forall V ctx(old selected:StoredLfpDatum.Data V)hi us ds grp,
  StoredLfpDatum.names selected=StoredLfpDatum.names old->
  length(StoredLfpDatum.names selected)=StoredLfpDatum.members selected->
  StoredContainerGroup.Facts ctx old hi us ds grp->StoredContainerGroup.Facts ctx selected hi us ds grp.
Proof.
  intros V ctx old selected hi us ds grp same count facts;constructor.
  - exact(StoredContainerGroup.nonempty _ _ _ _ _ _ facts).
  - exact(StoredContainerGroup.distinct _ _ _ _ _ _ facts).
  - intro n;rewrite same;exact(StoredContainerGroup.complete _ _ _ _ _ _ facts n).
  - intros p inside;destruct(StoredGroupCoordinates.member V selected(fst p)count
      ltac:(rewrite same;apply(StoredContainerGroup.complete _ _ _ _ _ _ facts);apply in_map;exact inside))as[bound equal].
    exists(StoredGroupCoordinates.index selected(fst p));split;[exact bound|symmetry;exact equal].
  - exact(StoredContainerGroup.instantiated _ _ _ _ _ _ facts).
Qed.
Section Nodes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Theorem selected:forall ops t,SourceNodeRuns.Runs ops env ctx t->
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  StoredFamilySelection.select env blocks(keyName(SourcePosTree.key t))=Some datum /\
  In datum blocks /\
  StoredContainerGroup.Facts ctx datum(hiAt ctx(length(SourcePosTree.ancestor t)))
    (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))(SourcePosTree.group t).
Proof.
  intros ops t[run[named rest]]datum.
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover ops
    (SourcePosTree.ancestor t)(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))(SourcePosTree.group t)
    (SourcePosTree.children t)run)as[old[recorded group]].
  destruct(StoredGroupCoordinates.member V old(keyName(SourcePosTree.key t))
    (StoredContainerCoverage.names_length C M H cval presentations old recorded)
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact named))as[bound name].
  destruct(StoredFamilySelection.at_member env ctx blocks cover old recorded _ bound)as[chosen[found[stored names]]].
  rewrite name in found;unfold datum,SourceNodeList.selected;rewrite found.
  split;[reflexivity|split;[exact stored|]].
  exact(same_names V ctx old chosen _ _ _ _ names
    (StoredContainerCoverage.names_length C M H cval presentations chosen stored)group).
Qed.
Theorem reached:forall ops j ts t,PosD ops env ctx j ts->SourcePosTree.Reached ts t->
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  In datum blocks /\StoredContainerGroup.Facts ctx datum(hiAt ctx(length(SourcePosTree.ancestor t)))
    (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))(SourcePosTree.group t).
Proof. intros ops j ts t deriv reached;exact(proj2(selected ops t(SourceNodeRuns.reached ops env ctx j ts t deriv reached))). Qed.
End Nodes.
End SourceCanonicalNodeGroup.
Print Assumptions SourceCanonicalNodeGroup.reached.
