(** Actual ordinary declaration checks retain the complete general state,
    including raw resolution and certified opaque reduce identities. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceScopes SourceDeclaration EnvironmentGrowth
  NatEquationInstall NatEquationInvariant NatWfInvariant NatDefinitionStage NatCertifiedDefinition
  SourceOrdinaryShape SourceOrdinaryInvariant SourceInstalledInvariant SourceInstalledValues
  SourceInstalledResolution SourceResolveStored SourceDataInvariant SourceFoundation
  SourceTrustStage SourceReduceInvariant SourceTrackedValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFoundationValues.
Import BlockInstallation CoreReduction CoreKnot.
Module I:=SourceInstalledInvariant.
Module F:=SourceFoundation.
Module R:=SourceInstalledResolution.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma header_semantic:forall env(model:EnvModel env)ops header ci
  (next:EnvModel(mkEnv(ci::env_consts env)(env_tables env))),
  I.Holds C M H env model->toConstantVal ci=header->const_value ci=None->SourceOrdinaryShape.dataInfo ci=false->
  checkConstantVal ops env header=ret tt->
  EnvironmentGrowth.Grows env(em_cval model)(mkEnv(ci::env_consts env)(env_tables env))(em_cval next)->
  I.Holds C M H (mkEnv(ci::env_consts env)(env_tables env))next.
Proof.
  intros env model ops header ci next old hci hn hd hc hg.
  apply(SourceInstalledValues.ordinary C M H env model ci next old hd).
  - change(Name_mem(cv_name(toConstantVal ci))reservedBasisNames=false);rewrite hci.
    exact(proj1(proj2(checkConstantVal_inv ops env header hc))).
  - exact hg.
  - apply SourceScopes.cons;[exact(I.scoped C M H env model old)|].
    split;[rewrite hci;exact(SourceDeclaration.checked_scope ops env header hc)|intros v hv;rewrite hn in hv;discriminate].
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env model old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env model old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
Qed.
Variables(fuel:nat)(mode:CheckMode).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem definition:forall env(model:EnvModel env),F.Holds C M H env model->forall pins header value hint next,
  NatDefinitionStage.check ops pins env header value hint=ret next->
  exists nextModel:EnvModel next,F.Holds C M H next nextModel.
Proof.
  intros env model old pins header value hint next hr.
  pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(NatCertifiedDefinition.install env model r calls pins header value hint next
    (I.scoped C M H env model sem)(I.structural C M H env model sem)(I.wf C M H env model sem)hr)
    as[nextModel[hg[hs[hn hw]]]].
  destruct(NatDefinitionStage.run ops pins env header value hint next hr)as[hc[hh[hout rest]]].
  subst next;exists nextModel;constructor.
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
  exists nextModel:EnvModel next,F.Holds C M H next nextModel.
Proof.
  intros env model old header value next hc hr;pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceValues.theorem_install env model r calls header value next hc hr)as[nextModel[hg hval]].
  destruct(SourceValues.theorem_run ops env header value next hr)as[hv[hout rest]].
  subst next;exists nextModel;constructor.
  - exact(header_semantic env model ops header(CIThm header)nextModel sem eq_refl eq_refl eq_refl hc hg).
  - apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
      exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
      exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_theorem ops env header hc)].
  - eapply SourceReduceInvariant.conservative;[exact hg|exact(F.reduce C M H env model old)|].
    intros c hcn hstored;exact(SourceTrackedValues.stored_reflect env(CIThm header)ltac:(intros;discriminate)c hstored).
Qed.
Theorem opaque:forall env(model:EnvModel env),F.Holds C M H env model->forall header value next,
  SourceTrustStage.opaque ops env header value=ret next->
  exists nextModel:EnvModel next,F.Holds C M H next nextModel.
Proof.
  intros env model old header value next hr;pose proof(F.semantic C M H env model old)as sem.
  set(calls:=fun phi=>F.pure C M H env model old phi fuel mode verified).
  destruct(SourceReduceInvariant.opaque env model r calls header value next(F.reduce C M H env model old)hr)
    as[nextModel[hg hcert]].
  destruct(SourceTrustStage.opaque_run ops env header value next hr)as[hc[hv hh]].
  destruct(SourceValues.opaque_run ops env header value next hv)as[hvalue hout].
  subst next;exists nextModel;constructor.
  - exact(header_semantic env model ops header(CIAxiom header)nextModel sem eq_refl eq_refl eq_refl hc hg).
  - apply R.ordinary;[exact(proj1(checkConstantVal_inv ops env header hc))|reflexivity|
      exact(SourceDataInvariant.table_presence _ _(I.data C M H env model sem))|
      exact(F.resolution C M H env model old)|exact(SourceResolveStored.checked_axiom ops env header hc)].
  - exact hcert.
Qed.
End Values.
End SourceFoundationValues.
Print Assumptions SourceFoundationValues.definition.
Print Assumptions SourceFoundationValues.theorem_value.
Print Assumptions SourceFoundationValues.opaque.
