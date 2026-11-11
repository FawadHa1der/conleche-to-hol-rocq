(** Index membership in the actual stored node family discharges every
    prefix-extension premise in admitted member and ancestor call landing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates SourceNodeLanding StoredIndexExtension TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeIndexLanding.
Import BlockPositivity NestedPositivity OpenTyping.
Section Top.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis own_recorded:In own blocks.
Hypothesis names:StoredLfpDatum.names own=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members own.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis count:ctxNumParams ctx<=length xs.
Hypothesis stored_count:length(StoredLfpDatum.params own phi)=ctxNumParams ctx.
Hypothesis own_fit:StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs).
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:SourceNodeOwners.ParentPtrs ns par.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis fits:forall t,In t ns->StoredLfpDatum.ParameterSat C M H
  (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
  (LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
  (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis contexts:forall t,In t ns->SourceNodeContextMotive.Node cval env phi ctx root trueVal t.
Local Abbreviation datum:=(SourceNodeAdmissible.datum env own blocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels env ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs).
Local Abbreviation Adm:=(SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Variable G:nat->nat->V->V->Prop.
Theorem extension:forall b,b<S(length ns)->forall m is,m<StoredLfpDatum.width(datum b)->
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi b m is)
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)m)->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues(datum b))(StoredLfpDatum.frozenEnv(datum b))
    (psi b)(frame b)(StoredLfpDatum.indexFields(datum b)m(psi b))is.
Proof.
  intros b bounded m is width inside.
  apply(StoredIndexExtension.extends C M H(datum b)cval
    (StoredContainerCoverage.clauses C M H cval presentations(datum b)
      (SourceNodeList.datum_recorded V own blocks env ns b own_recorded))(psi b)(frame b)m is);try assumption.
  destruct b as[|b];[exact own_fit|].
  change(StoredLfpDatum.ParameterSat C M H
    (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key(nth b ns SourcePosTree.defaultTree))))
    (LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key(nth b ns SourcePosTree.defaultTree))))
      (keyLevels(SourcePosTree.key(nth b ns SourcePosTree.defaultTree))))
    (SourceNodeList.nodeFrame C M H cval env ctx phi base xs(nth b ns SourcePosTree.defaultTree))).
  apply fits;apply nth_In;lia.
Qed.
Theorem member:forall owner prog sigma,Val owner G prog sigma->forall m,m<length(ctxNames ctx)->forall is,
  length is=nth m(ctxNumIndices ctx)0->length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0->
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi 0 m is)
    (StoredLfpDatum.indices C M H own phi(frame 0)m)->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is)->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m is /\
  G 0 m(SourceNodeAdmissible.point C M env own blocks ns phi 0 m is)y.
Proof.
  intros owner prog sigma admitted m bound is size arity inside y element.
  assert(width:m<StoredLfpDatum.width own).
  { rewrite members in bound;exact(Nat.lt_le_trans _ _ _ bound
      (StoredLfpDatum.members_first C M H own cval(StoredContainerCoverage.clauses C M H cval presentations own own_recorded))). }
  pose proof(extension 0 ltac:(lia)m is width inside)as extends.
  eapply SourceNodeLanding.member;try eassumption.
Qed.
Theorem nested:forall owner prog sigma,SourceNodeReadback.ClosedStack prog->Val owner G prog sigma->forall i h,
  nth_error(rev prog)i=Some h->forall is,length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
  SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h))<StoredLfpDatum.width(datum(owner i))->
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi(owner i)
    (SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))is)
    (StoredLfpDatum.indices C M H(datum(owner i))(psi(owner i))(frame(owner i))
      (SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h))))->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-hiAt ctx i))is)->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs(owner i)
    (SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))is /\
  G(owner i)(SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))
    (SourceNodeAdmissible.point C M env own blocks ns phi(owner i)(SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))is)y.
Proof.
  intros owner prog sigma closed admitted i h selected is size width inside y element.
  destruct(SourceNodeAdmissible.nested C M H cval env ctx own blocks ns phi base xs root owner G prog sigma admitted i h selected)
    as[pos[bound rest]].
  pose proof(extension(owner i)ltac:(lia)_ is width inside)as extends.
  eapply SourceNodeLanding.nested;try eassumption.
Qed.
End Top.
End SourceNodeIndexLanding.
Print Assumptions SourceNodeIndexLanding.member.
Print Assumptions SourceNodeIndexLanding.nested.
