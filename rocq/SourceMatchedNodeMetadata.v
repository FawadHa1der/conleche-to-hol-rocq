(** A successful source class matcher against an executed node determines
    the same recorded datum, member, and preserving universe valuation.
    All family and declaration metadata are recovered from the run. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor
  NestedPosDeriv StoredLfpDatum StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates
  StoredFormerSyntax StoredConstructorReading SourceTargetClasses SourceCanonicalClasses SourceNodeMatch
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeMetadata SourceCanonicalNodeGroup SourceNodeCoordinates SourceNodeAdmissible.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMatchedNodeMetadata.
Import BlockInstallation BlockPositivity BlockRecursors NestedPositivity.
Section Metadata.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cv:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cv).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cv presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cv datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem checked_at:forall (walkOps:CheckerOps)ops p tys out c ns b phi,
  let t:=SourceNodeOwners.SourceNodeOwners.entry ns b in
  let datum:=SourceNodeAdmissible.datum env own blocks ns b in
  let member:=SourceNodeAdmissible.component env own blocks ns b(majorInd(SourceTargetClasses.major out c))in
  0<b->SourceNodeRuns.Runs walkOps env ctx t->
  SourceNodeMatch.Matches ops env p tys ctx(SourceTargetClasses.major out c)t->
  In datum blocks /\
  SourceCanonicalClasses.datum own blocks env out c=datum /\
  SourceCanonicalClasses.member own blocks env p out c=member /\
  member<StoredLfpDatum.members datum /\
  (forall n,SourceCanonicalClasses.levels env out phi c n=SourceNodeAdmissible.levels env ns phi b n) /\
  (forall psi,length(StoredLfpDatum.params datum psi)=length(keyArgs(SourcePosTree.key t))) /\
  exists decl caps,Env_find env(majorInd(SourceTargetClasses.major out c))=Some(CIInd decl caps) /\
    cv_lparams decl=SourceNodeList.levelParams env(keyName(SourcePosTree.key t)).
Proof.
  intros walkOps ops p tys out c ns b phi t datum member positive run matched.
  pose proof(proj1 matched)as outside;pose proof(proj1(proj2 matched))as named.
  assert(selected:datum=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
    by(apply SourceNodeCoordinates.datum;exact positive).
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cv own presentations cover walkOps t run)as[_[recorded group]].
  rewrite <-selected in recorded,group.
  assert(inNames:In(majorInd(SourceTargetClasses.major out c))(StoredLfpDatum.names datum)).
  { apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact named. }
  assert(keyName:In(keyName(SourcePosTree.key t))(StoredLfpDatum.names datum)).
  { apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact(proj1(proj2 run)). }
  pose proof(SourceNodeMatch.class_family V env ctx blocks cover
    (StoredContainerCoverage.names_length C M H cv presentations)own out c t datum outside recorded inNames keyName)as family.
  rewrite <-selected in family.
  assert(sameMember:SourceCanonicalClasses.member own blocks env p out c=member).
  { unfold SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite outside.
    unfold member,SourceNodeAdmissible.component.
    unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum in family;rewrite outside in family.
    unfold SourceCanonicalClasses.outsideMember;rewrite family;reflexivity. }
  destruct(StoredGroupCoordinates.member V datum(majorInd(SourceTargetClasses.major out c))
    (StoredContainerCoverage.names_length C M H cv presentations datum recorded)inNames)as[bound name].
  change(member<StoredLfpDatum.members datum)in bound.
  destruct(SourceNodeMetadata.checked C M H env ctx cv own presentations cover syntax readings walkOps t run)
    as[lps[unique[arity[counts[common[keyParams[groupParams inferred]]]]]]].
  rewrite <-selected in counts,common.
  destruct(common member bound)as[decl[caps[found levels]]].
  change(StoredLfpDatum.member datum member=majorInd(SourceTargetClasses.major out c))in name.
  rewrite name in found.
  split;[exact recorded|split;[exact family|split;[exact sameMember|split;[exact bound|]]]].
  split.
  - intro n;unfold SourceNodeAdmissible.levels;rewrite(SourceNodeCoordinates.levels env ns phi b positive).
    exact(SourceNodeMatch.class_levels ops env p tys ctx out c t phi matched
      ltac:(rewrite keyParams;apply groupParams;exact named)decl caps found n).
  - split;[exact counts|exists decl,caps;split;[exact found|rewrite keyParams;exact levels]].
Qed.
Definition checked (ops:CheckerOps):=checked_at ops ops.
End Metadata.
End SourceMatchedNodeMetadata.
Print Assumptions SourceMatchedNodeMetadata.checked.
