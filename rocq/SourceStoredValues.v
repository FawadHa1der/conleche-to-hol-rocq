(** Actual definition, theorem and opaque checks preserve all stored
    container presentations in the same foundation model as their values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceValues NatDefinitionStage SourceTrustStage
  SourceModelExtension SourceFoundation SourceFoundationValuesGrowth SourceStoredFoundation SourceStoredOrdinary.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredValues.
Import BlockInstallation CoreReduction CoreKnot.
Module S:=SourceStoredFoundation.
Module G:=SourceFoundationValuesGrowth.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem definition:forall env(model:EnvModel env),S.State C M H env model->forall pins header value hint next,
  NatDefinitionStage.check ops pins env header value hint=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  intros env model old pins header value hint next run.
  destruct(G.definition C M H fuel mode verified env model(S.foundation C M H env model old)
    pins header value hint next run)as[nextModel[foundation growth]].
  destruct(NatDefinitionStage.run ops pins env header value hint next run)as[hc[hh[hout rest]]].
  subst next;exists nextModel;constructor.
  exact(SourceStoredOrdinary.cons C M H env model(CIDefn header value hint)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
Theorem theorem_value:forall env(model:EnvModel env),S.State C M H env model->forall header value next,
  checkConstantVal ops env header=ret tt->SourceValues.checkThmVal ops env header value=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  intros env model old header value next hc run.
  destruct(G.theorem_value C M H fuel mode verified env model(S.foundation C M H env model old)
    header value next hc run)as[nextModel[foundation growth]].
  destruct(SourceValues.theorem_run ops env header value next run)as[hv[hout rest]].
  subst next;exists nextModel;constructor.
  exact(SourceStoredOrdinary.cons C M H env model(CIThm header)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
Theorem opaque:forall env(model:EnvModel env),S.State C M H env model->forall header value next,
  SourceTrustStage.opaque ops env header value=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  intros env model old header value next run.
  destruct(G.opaque C M H fuel mode verified env model(S.foundation C M H env model old)
    header value next run)as[nextModel[foundation growth]].
  destruct(SourceTrustStage.opaque_run ops env header value next run)as[hc[hv hh]].
  destruct(SourceValues.opaque_run ops env header value next hv)as[hvalue hout].
  subst next;exists nextModel;constructor.
  exact(SourceStoredOrdinary.cons C M H env model(CIAxiom header)nextModel old foundation
    (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
End Values.
End SourceStoredValues.
Print Assumptions SourceStoredValues.definition.
Print Assumptions SourceStoredValues.theorem_value.
Print Assumptions SourceStoredValues.opaque.
