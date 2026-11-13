(** Every member named by an executed nested node has exactly the node
    key's parameter count. This includes members with no constructors and
    uses the selected stored family shared by class and node lookup. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall BlockPositivity
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredConstructorFacts StoredContainerCoverage
  StoredContainerGroup StoredGroupCoordinates SourcePosTree SourceNodeRuns SourceNodeList
  SourceCanonicalNodeGroup SourceNodeMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeParameterCount.
Import BlockInstallation BlockPositivity.
Section Count.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem checked:forall ops t,SourceNodeRuns.Runs ops env ctx t->forall n np cs,
  In n(map fst(SourcePosTree.group t))->nestContainer ctx n=Some(np,cs)->
  np=length(keyArgs(SourcePosTree.key t)).
Proof.
  intros ops t run n np cs named container.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)
    as[selected[recorded group]].
  pose(datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))).
  fold datum in selected,recorded,group.
  destruct(StoredGroupCoordinates.member V datum n
    (StoredContainerCoverage.names_length C M H cval presentations datum recorded)
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact named))as[bound name].
  destruct(StoredFormerSyntax.telescope env cval datum(syntax datum recorded)_ bound)as[cv[caps[found raw]]].
  destruct(StoredConstructorFacts.block C M H env ctx datum(readings datum recorded)
    (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)_ bound cv caps np cs
    found ltac:(rewrite name;exact container))as[lps[common[count rest]]].
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings ops t run)
    as[ls[unique[arity[count' tail]]]].
  fold datum in count'.
  exact(eq_trans(eq_sym(count(fun _=>0)))(count'(fun _=>0))).
Qed.
End Count.
End SourceNodeParameterCount.
Print Assumptions SourceNodeParameterCount.checked.
