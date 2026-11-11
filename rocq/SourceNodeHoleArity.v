(** Every hole in an executed owner group has enough source arity for
    its key parameters. The bound follows from the recorded raw former
    telescope and actual group counts, including empty constructor rows. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockPositivity NestedPosDeriv StoredLfpDatum
  StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates StoredGroupArity
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeOwners SourceCanonicalNodeGroup SourceNodeMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeHoleArity.
Import BlockPositivity NestedPositivity.
Section Arity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem group:forall ops t,SourceNodeRuns.Runs ops env ctx t->forall h,In h(SourceNodeOwners.group ctx t)->
  length(keyArgs(holeKey h))<=nestArity ctx(keyName(holeKey h)).
Proof.
  intros ops t run h member.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[_[recorded group]].
  set(datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))in *.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings ops t run)
    as[lps[unique[arity[counts rest]]]].
  fold datum in counts.
  unfold SourceNodeOwners.group,grpNews in member;apply in_map_iff in member as[p[<- inside]];cbn[holeKey keyArgs keyName].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group p inside)as[m[bound name]].
  rewrite name,(StoredGroupArity.member C M H env ctx cval datum
    (StoredContainerCoverage.clauses C M H cval presentations datum recorded)(syntax datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)m bound(fun _=>0)),counts;lia.
Qed.
End Arity.
End SourceNodeHoleArity.
Print Assumptions SourceNodeHoleArity.group.
