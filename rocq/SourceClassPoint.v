(** Generated calls use the exact stored index universe of their returned
    class. Matching a real node preserves the tagged index point without
    identifying universe-valued functions by extensionality. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity BlockRecursor
  StoredLfpDatum StoredLevelSyntax StoredContainerCoverage StoredFormerSyntax StoredConstructorReading
  SourceTargetClasses SourceCanonicalClasses SourcePosTree SourceNodeRuns SourceNodeMatch
  SourceNodeAdmissible SourceMatchedNodeMetadata TupleTower.
Unset Implicit Arguments.
Module SourceClassPoint.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Point.
Context{V:Type}(C:P.Ops V)(M:P.Meta V).
Definition point(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(env:Env)
  (p:InductiveBlocks.BlockShape)(out:list SourceTargetClasses.Row)(phi:Name->nat)c is:=
  TupleTowers.tupW C M
    (StoredLfpDatum.indexLevel(SourceCanonicalClasses.datum own blocks env out c)
      (SourceCanonicalClasses.member own blocks env p out c)(SourceCanonicalClasses.levels env out phi c))is.
Theorem own:forall own blocks env p out phi c m ns,
  majorMember(SourceTargetClasses.major out c)=Some m->InductiveBlocks.recTgtAt p c=m->forall is,
  point own blocks env p out phi c is=SourceNodeAdmissible.point C M env own blocks ns phi 0 m is.
Proof.
  intros own blocks env p out phi c m ns selected target is.
  unfold point,SourceCanonicalClasses.datum,SourceTargetClasses.datum,SourceCanonicalClasses.member,SourceTargetClasses.member,
    SourceCanonicalClasses.levels,SourceTargetClasses.levels.
  rewrite selected,target;reflexivity.
Qed.
Context(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levelSyntax:forall datum,In datum blocks->StoredLevelSyntax.Holds datum.
Theorem matched:forall walkOps ops p tys out c ns b phi,
  0<b->SourceNodeRuns.Runs walkOps env ctx(SourceNodeOwners.SourceNodeOwners.entry ns b)->
  SourceNodeMatch.Matches ops env p tys ctx(SourceTargetClasses.major out c)(SourceNodeOwners.SourceNodeOwners.entry ns b)->
  forall is,point own blocks env p out phi c is=
    SourceNodeAdmissible.point C M env own blocks ns phi b
      (SourceNodeAdmissible.component env own blocks ns b(majorInd(SourceTargetClasses.major out c)))is.
Proof.
  intros walkOps ops p tys out c ns b phi positive run matchRun is.
  destruct(SourceMatchedNodeMetadata.checked_at C M H env ctx cval own presentations cover syntax readings
    walkOps ops p tys out c ns b phi positive run matchRun)
    as[recorded[family[member[bound[equal rest]]]]].
  unfold point,SourceNodeAdmissible.point;rewrite family,member.
  rewrite(StoredLevelSyntax.index_level _(SourceCanonicalClasses.levels env out phi c)
    (SourceNodeAdmissible.levels env ns phi b)(levelSyntax _ recorded _ _ equal));reflexivity.
Qed.
End Point.
End SourceClassPoint.
Print Assumptions SourceClassPoint.own.
Print Assumptions SourceClassPoint.matched.
