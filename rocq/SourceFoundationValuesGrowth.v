(** Actual ordinary declarations preserve the complete foundation in the
    very same model that extends all previously installed values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceScopes SourceDeclaration EnvironmentGrowth
  NatEquationInstall NatEquationInvariant NatWfInvariant NatDefinitionStage NatCertifiedDefinition
  SourceOrdinaryShape SourceOrdinaryInvariant SourceInstalledInvariant SourceInstalledValues
  SourceInstalledResolution SourceResolveStored SourceDataInvariant SourceFoundation
  SourceTrustStage SourceReduceInvariant SourceTrackedValues SourceFoundationValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFoundationValuesGrowth.
Import BlockInstallation CoreReduction CoreKnot.
Module I:=SourceInstalledInvariant.
Module F:=SourceFoundation.
Module R:=SourceInstalledResolution.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem definition:forall env(model:EnvModel env),F.Holds C M H env model->forall pins header value hint next,
  NatDefinitionStage.check ops pins env header value hint=ret next->
  exists nextModel:EnvModel next,F.Holds C M H next nextModel /\
    EnvironmentGrowth.Grows env(em_cval model)next(em_cval nextModel).
Proof.
  intros env model old pins header value hint next hr.
  pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(NatCertifiedDefinition.install env model r calls pins header value hint next
    (I.scoped C M H env model sem)(I.structural C M H env model sem)(I.wf C M H env model sem)hr)
    as[nextModel[hg[hs[hn hw]]]].
  destruct(NatDefinitionStage.run ops pins env header value hint next hr)as[hc[hh[hout rest]]].
  subst next;exists nextModel;split;[|exact hg];constructor.
  - apply(SourceInstalledValues.ordinary C M H env model(CIDefn header value hint)nextModel sem eq_refl);
      [exact(proj1(proj2(checkConstantVal_inv ops env header hc)))|exact hg|exact hs|exact hn|exact hw].
  - apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
      exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
      exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_definition ops env header value hint hc hh)].
  - eapply SourceReduceInvariant.conservative;[exact hg|exact(F.reduce C M H env model old)|].
    intros c hcn hstored;exact(SourceTrackedValues.stored_reflect env(CIDefn header value hint)ltac:(intros;discriminate)c hstored).
Qed.
Theorem theorem_value:forall env(model:EnvModel env),F.Holds C M H env model->forall header value next,
  checkConstantVal ops env header=ret tt->SourceValues.checkThmVal ops env header value=ret next->
  exists nextModel:EnvModel next,F.Holds C M H next nextModel /\
    EnvironmentGrowth.Grows env(em_cval model)next(em_cval nextModel).
Proof.
  intros env model old header value next hc hr;pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceValues.theorem_install env model r calls header value next hc hr)as[nextModel[hg hval]].
  destruct(SourceValues.theorem_run ops env header value next hr)as[hv[hout rest]].
  subst next;exists nextModel;split;[|exact hg];constructor.
  - exact(SourceFoundationValues.header_semantic C M H env model ops header(CIThm header)nextModel sem eq_refl eq_refl eq_refl hc hg).
  - apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
      exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
      exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_theorem ops env header hc)].
  - eapply SourceReduceInvariant.conservative;[exact hg|exact(F.reduce C M H env model old)|].
    intros c hcn hstored;exact(SourceTrackedValues.stored_reflect env(CIThm header)ltac:(intros;discriminate)c hstored).
Qed.
Theorem opaque:forall env(model:EnvModel env),F.Holds C M H env model->forall header value next,
  SourceTrustStage.opaque ops env header value=ret next->
  exists nextModel:EnvModel next,F.Holds C M H next nextModel /\
    EnvironmentGrowth.Grows env(em_cval model)next(em_cval nextModel).
Proof.
  intros env model old header value next hr;pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceReduceInvariant.opaque env model r calls header value next(F.reduce C M H env model old)hr)
    as[nextModel[hg hcert]].
  destruct(SourceTrustStage.opaque_run ops env header value next hr)as[hc[hv hh]].
  destruct(SourceValues.opaque_run ops env header value next hv)as[hvalue hout].
  subst next;exists nextModel;split;[|exact hg];constructor.
  - exact(SourceFoundationValues.header_semantic C M H env model ops header(CIAxiom header)nextModel sem eq_refl eq_refl eq_refl hc hg).
  - apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
      exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
      exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_axiom ops env header hc)].
  - exact hcert.
Qed.
End Values.
End SourceFoundationValuesGrowth.
Print Assumptions SourceFoundationValuesGrowth.definition.
Print Assumptions SourceFoundationValuesGrowth.theorem_value.
Print Assumptions SourceFoundationValuesGrowth.opaque.
