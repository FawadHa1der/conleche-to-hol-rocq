(** Actual definition, theorem and opaque checks preserve all stored
    container presentations and typed signatures in the same foundation model as their values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceValues NatDefinitionStage SourceTrustStage
  SourceModelExtension SourceFoundation SourceFoundationValuesGrowth SourceStoredFoundation SourceSignedFoundation SourceSignedOrdinary.
From ConLeche Require Import SourceCapableFoundation SourceCapableOrdinary.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapableValues.
Import BlockInstallation CoreReduction CoreKnot.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem definition:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall pins header value hint next,
  NatDefinitionStage.check ops pins env header value hint=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  intros env model old pins header value hint next run.
  destruct(SourceFoundationValuesGrowth.definition C M H fuel mode verified env model(SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model old)))
    pins header value hint next run)as[nextModel[foundation growth]].
  destruct(NatDefinitionStage.run ops pins env header value hint next run)as[hc[hh[hout rest]]].
  subst next;exists nextModel;constructor.
  exact(SourceCapableOrdinary.cons C M H env model(CIDefn header value hint)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
Theorem theorem_value:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall header value next,
  checkConstantVal ops env header=ret tt->SourceValues.checkThmVal ops env header value=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  intros env model old header value next hc run.
  destruct(SourceFoundationValuesGrowth.theorem_value C M H fuel mode verified env model(SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model old)))
    header value next hc run)as[nextModel[foundation growth]].
  destruct(SourceValues.theorem_run ops env header value next run)as[hv[hout rest]].
  subst next;exists nextModel;constructor.
  exact(SourceCapableOrdinary.cons C M H env model(CIThm header)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
Theorem opaque:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall header value next,
  SourceTrustStage.opaque ops env header value=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  intros env model old header value next run.
  destruct(SourceFoundationValuesGrowth.opaque C M H fuel mode verified env model(SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model old)))
    header value next run)as[nextModel[foundation growth]].
  destruct(SourceTrustStage.opaque_run ops env header value next run)as[hc[hv hh]].
  destruct(SourceValues.opaque_run ops env header value next hv)as[hvalue hout].
  subst next;exists nextModel;constructor.
  exact(SourceCapableOrdinary.cons C M H env model(CIAxiom header)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
End Values.
End SourceCapableValues.
Print Assumptions SourceCapableValues.definition.
Print Assumptions SourceCapableValues.theorem_value.
Print Assumptions SourceCapableValues.opaque.
