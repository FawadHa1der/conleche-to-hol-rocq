(** Actual value stages preserve the source model and the persistent
    opaque reduce identities needed by later trusted axiom records. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  EnvironmentGrowth BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceScopes
  SourceOrdinaryShape SourceOrdinaryInvariant SourceBasisPreservation SourcePartialInvariant
  SourceTrustStage SourceReduceInvariant SourceAxiomInvariant NatDefinitionStage NatCertifiedDefinition
  NatEquationInvariant NatWfInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrackedValues.
Import BlockInstallation CoreReduction CoreKnot.
Module I:=SourcePartialInvariant.
Module BP:=SourceBasisPreservation.
Lemma stored_reflect : forall env ci,
  (forall cv,ci<>CIAxiom cv) ->forall c,
  SourceTrustStage.reduceStoredOk(mkEnv(ci::env_consts env)(env_tables env))c=true ->
  SourceTrustStage.reduceStoredOk env c=true.
Proof.
  intros env ci hn c h;unfold SourceTrustStage.reduceStoredOk in *.
  destruct(Env_find(mkEnv(ci::env_consts env)(env_tables env))c)as[found|]eqn:hf;[|discriminate].
  destruct(Env_find_prepend_inv env ci found c hf)as[[he hci]|[hne hold]];[|rewrite hold;exact h].
  subst found;destruct ci;try discriminate;exfalso;exact(hn val eq_refl).
Qed.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem definition : forall env(m:EnvModel env),I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  forall pins header value hint out,NatDefinitionStage.check ops pins env header value hint=ret out ->
  exists outModel:EnvModel out,I.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m old cert pins header value hint out hr.
  set(calls:=fun phi=>I.core C M H env m old phi fuel mode verified).
  destruct(NatCertifiedDefinition.install env m r calls pins header value hint out
    (I.scoped C M H env m old)(I.structural C M H env m old)(I.wf C M H env m old)hr)
    as[outModel[hg[hs[hn hw]]]].
  destruct(NatDefinitionStage.run ops pins env header value hint out hr)as[hc[hh[hout rest]]].
  pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hreserved.
  exists outModel;split.
  - constructor.
    + rewrite hout;apply BP.ordinary_whole;[exact(I.whole C M H env m old)|exact hreserved].
    + rewrite hout;apply BP.ordinary_dependency;[exact hreserved|exact(I.dependency C M H env m old)].
    + subst out;eapply I.ordinary_agreement;[exact(I.agreement C M H env m old)|exact hreserved|exact hg].
    + exact(eq_trans(SourceOrdinaryShape.growth_tables _ _ _ _ hg)(I.tables C M H env m old)).
    + rewrite hout;apply SourceOrdinaryShape.cons;[exact(I.shape C M H env m old)|reflexivity].
    + exact hs.
    + exact hn.
    + exact hw.
  - eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hcn hstored;rewrite hout in hstored.
    exact(stored_reflect env(CIDefn header value hint)ltac:(intros;discriminate)c hstored).
Qed.
Theorem theorem_value : forall env(m:EnvModel env),I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  forall header value out,checkConstantVal ops env header=ret tt ->SourceValues.checkThmVal ops env header value=ret out ->
  exists outModel:EnvModel out,I.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m old cert header value out hc hr.
  set(calls:=fun phi=>I.core C M H env m old phi fuel mode verified).
  destruct(SourceValues.theorem_install env m r calls header value out hc hr)as[outModel[hg hval]].
  destruct(SourceValues.theorem_run ops env header value out hr)as[hv[hout rest]].
  pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hn.
  exists outModel;split.
  - constructor.
    + rewrite hout;apply BP.ordinary_whole;[exact(I.whole C M H env m old)|exact hn].
    + rewrite hout;apply BP.ordinary_dependency;[exact hn|exact(I.dependency C M H env m old)].
    + subst out;eapply I.ordinary_agreement;[exact(I.agreement C M H env m old)|exact hn|exact hg].
    + rewrite hout;exact(I.tables C M H env m old).
    + rewrite hout;apply SourceOrdinaryShape.cons;[exact(I.shape C M H env m old)|reflexivity].
    + exact(SourceScopes.theorem ops env header value out(I.scoped C M H env m old)hc hr).
    + eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env m old)].
      intros c hcn hs;rewrite hout in hs;exact(SourceOrdinaryInvariant.stored_reflect env(CIThm header)eq_refl c hs).
    + eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env m old)].
      intros c hcn hs;rewrite hout in hs;exact(SourceOrdinaryInvariant.stored_reflect env(CIThm header)eq_refl c hs).
  - eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hcn hs;rewrite hout in hs;exact(stored_reflect env(CIThm header)ltac:(intros;discriminate)c hs).
Qed.
Theorem opaque : forall env(m:EnvModel env),I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  forall header value out,SourceTrustStage.opaque ops env header value=ret out ->
  exists outModel:EnvModel out,I.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m old cert header value out hr.
  set(calls:=fun phi=>I.core C M H env m old phi fuel mode verified).
  destruct(SourceReduceInvariant.opaque env m r calls header value out cert hr)as[outModel[hg hcert]].
  destruct(SourceTrustStage.opaque_run ops env header value out hr)as[hc[hv hh]].
  destruct(SourceValues.opaque_run ops env header value out hv)as[hvalue hout].
  exists outModel;split;[subst out;exact(SourceAxiomInvariant.preserves C M H env m ops header outModel old hc hg)|exact hcert].
Qed.
End Models.
End SourceTrackedValues.
Print Assumptions SourceTrackedValues.definition.
Print Assumptions SourceTrackedValues.theorem_value.
Print Assumptions SourceTrackedValues.opaque.
