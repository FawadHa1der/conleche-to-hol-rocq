(** The fitting and index-agreement part of actual node admission.
    Its witness is a satisfying ancestor valuation agreeing outside the
    holes, as required by upstream AdmVal. Ownership and call hypotheses
    are deliberately not erased into this projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping HoleMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage NestedSubstitutionReading SourcePosTree SourceStackBindings
  SourceNodeRuns SourceNodeList SourceNodeParameters SourceNodeValuation SourceNodeAncestorFrame
  SourceNodeBindingMotive SourceNodeContextMotive SourceNodeIndexAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeAdmission.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping.
Section Admission.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Variables(root:list Expr)(base:nat->V)(xs:list V).
Definition Witness t rho:=exists sigma,
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)))sigma /\
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length(SourcePosTree.ancestor t)))(ctxNumParams ctx)
    (hiAt ctx(length(SourcePosTree.ancestor t))))sigma
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t)) /\
  rho=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length(SourcePosTree.ancestor t)))sigma
    (keyArgs(SourcePosTree.key t)))base.
Lemma key_frames:forall fuel t,SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->
  SourceNodeBindingMotive.Node ctx root t->
  Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Proof.
  intros fuel t run depth[bound known].
  set(vars:=SourceStackBindings.vars ctx root(SourcePosTree.ancestor t))in *.
  rewrite <-(SourceStackBindings.depth ctx root(SourcePosTree.ancestor t)depth).
  apply Forall_forall;intros e inside;apply(SourceVariableBindings.known_frame vars e).
  - intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst;exact frame.
  - exact(proj1(Forall_forall _ _)known e inside).
  - exact(proj1(proj1(Forall_forall _ _)(proj2(proj2(proj2 run)))e inside)).
Qed.
Theorem checked:forall fuel t rho,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  SourceNodeBindingMotive.Node ctx root t->StoredLfpDatum.width datum=StoredLfpDatum.members datum->Witness t rho->
  StoredLfpDatum.ParameterSat C M H datum psi rho /\forall c,c<StoredLfpDatum.width datum->
    StoredLfpDatum.indices C M H datum psi rho c=
      StoredLfpDatum.indices C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)c.
Proof.
  intros fuel t rho datum psi run depth count binding width[sigma[sat[agree ->]]].
  pose proof(key_frames fuel t run depth binding)as frames.
  destruct binding as[bound known].
  pose proof(SourceStackBindings.depth ctx root(SourcePosTree.ancestor t)depth)as size.
  split.
  - pose proof(proj1(SourceNodeParameters.checked C M H env model phi mode ctx own presentations cover signatures syntax readings
      infer_calls defeq_calls eager_calls fuel t _ sigma base run size bound known sat))as fit.
    rewrite size in fit;exact fit.
  - exact(SourceNodeIndexAgreement.all_width C M H TupleExt env ctx cval own presentations cover syntax readings
      (opsAt mode fuel)t phi base xs sigma run count frames agree width).
Qed.
Theorem true_frame:forall fuel t,SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->
  ctxNumParams ctx<=length xs->SourceNodeBindingMotive.Node ctx root t->
  SourceNodeContextMotive.Node cval env phi ctx root(SourceNodeValuation.trueVal C M H cval env phi ctx base xs)t->
  Witness t(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Proof.
  intros fuel t run depth count binding[closed sat].
  exists(SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t));split;[exact sat|split].
  - intros i outside;reflexivity.
  - exact(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))
      (key_frames fuel t run depth binding)).
Qed.
End Admission.
End SourceNodeAdmission.
Print Assumptions SourceNodeAdmission.checked.
Print Assumptions SourceNodeAdmission.true_frame.
