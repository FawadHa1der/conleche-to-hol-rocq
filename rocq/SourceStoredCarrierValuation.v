(** The recorded named-former equations discharge full-carrier valuation
    equality at the root and at every executed nested node. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono SourceFrame SourceOpenBindings GeneratedPrefixClosed
  StoredLfpDatum StoredFormerSyntax StoredFormerSignature StoredFormerLevels StoredConstructorReading
  StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates StoredGroupValues StoredNamedHoleValue
  NestedPosDeriv NestedSubstitutionReading SourcePosTree SourceNodeRuns SourceNodeList SourceNodeMetadata
  SourceCanonicalNodeGroup SourceNodeReadback SourceNodeValuation SourceNodeAncestorFrame
  SourceRootValuation SourceRootMemberHole SourceCarrierValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredCarrierValuation.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Theorem root:
  StoredLfpDatum.Clause C M H own cval->StoredFormerSignature.Holds C M H own cval->
  StoredFormerSyntax.Holds env cval own->StoredFormerLevels.Holds env cval own->
  StoredLfpDatum.names own=ctxNames ctx->length(ctxNames ctx)=StoredLfpDatum.members own->
  (forall m cv caps,m<StoredLfpDatum.members own->Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx)->
  length(ctxParams ctx)=ctxNumParams ctx->SourceOpenBindings.Bound(ctxParams ctx)->forall phi base xs,
  ctxNumParams ctx<=length xs->length(StoredLfpDatum.params own phi)=ctxNumParams ctx->
  StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs)->forall i,
  StoredLfpDatum.frame C M H own phi(SourceRootValuation.parameters ctx base xs)
    (StoredLfpDatum.carrier C M H own phi(SourceRootValuation.parameters ctx base xs))i=
  SourceNodeValuation.trueVal C M H cval env phi ctx base xs[]i.
Proof.
  intros clause signature syntax levels names members common paramCount bindings phi base xs count storedCount satisfied.
  apply(SourceCarrierValuation.root C M H cval env phi ctx base xs own(eq_sym members));intros m member.
  exact(SourceRootMemberHole.reading C M H env model ctx own clause signature syntax levels names members common paramCount bindings
    phi base xs[]m count storedCount satisfied member).
Qed.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Theorem node:forall(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)ops t phi base xs,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let rho:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in let ds:=keyArgs(SourcePosTree.key t)in
  let grp:=SourcePosTree.group t in
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack prog->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->StoredLfpDatum.ParameterSat C M H datum psi rho->
  HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp rho(StoredLfpDatum.carrier C M H datum psi rho))
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog)=
  SourceNodeValuation.trueVal C M H cval env phi ctx base xs(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros TupleExt ops t phi base xs datum psi rho prog us ds grp run count parameters stack frames fit.
  symmetry;apply(SourceCarrierValuation.group C M H cval env phi ctx base xs datum psi prog us ds grp rho
    count parameters stack frames);intros p inside.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[_[recorded group]].
  fold datum in recorded,group.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings ops t run)
    as[lps[unique[arity[counts[common[keyLevels[groupLevels rest]]]]]]].
  fold datum in counts,common.
  destruct(StoredGroupCoordinates.member V datum(fst p)
    (StoredContainerCoverage.names_length C M H cval presentations datum recorded)
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);apply in_map;exact inside))as[bound name].
  destruct(common _ bound)as[cv[caps[found declared]]].
  assert(frame:rho=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length prog))
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog)ds)base).
  { exact(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))frames). }
  assert(level:psi=UniverseCompare.substFn phi(cv_lparams cv)us).
  { unfold psi;rewrite keyLevels,declared;reflexivity. }
  rewrite frame in fit|-*;rewrite level in fit|-*;rewrite <-name at 1.
  apply(StoredNamedHoleValue.reading C M H env model datum(StoredContainerCoverage.clauses C M H cval presentations datum recorded)
    (signatures datum recorded)(levels datum recorded)_ cv caps phi us ds(hiAt ctx(length prog))_ base bound found).
  - rewrite declared;exact arity.
  - symmetry;apply counts.
  - exact fit.
Qed.
End Values.
End SourceStoredCarrierValuation.
Print Assumptions SourceStoredCarrierValuation.node.
