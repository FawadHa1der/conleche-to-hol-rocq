(** Actual definition, theorem and axiom installations preserve the general
    source foundation, including previously installed families and tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceScopes EnvironmentGrowth
  NatEquationInstall NatEquationInvariant NatWfInvariant NatDefinitionStage NatCertifiedDefinition
  SourceBasisStage SourceBasisPreservation SourceOrdinaryShape SourceOrdinaryInvariant
  SourcePartialInvariant SourceInstalledInvariant SourceModelExtension SourceDataInvariant SourceRecursorEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledValues.
Import BlockInstallation CoreReduction CoreKnot.
Module I:=SourceInstalledInvariant.
Module BS:=SourceBasisStage.
Module BP:=SourceBasisPreservation.
Module P0:=SourcePartialInvariant.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma ordinary:forall env(model:EnvModel env)ci(next:EnvModel(BS.B.addConstant ci env)),
  I.Holds C M H env model->SourceOrdinaryShape.dataInfo ci=false->Name_mem(ci_name ci)reservedBasisNames=false->
  EnvironmentGrowth.Grows env(em_cval model)(BS.B.addConstant ci env)(em_cval next)->
  SourceScopes.Scoped(BS.B.addConstant ci env)->
  NatEquationInvariant.Certified(BS.B.addConstant ci env)(em_cval next)->
  NatWfInvariant.Certified(BS.B.addConstant ci env)(em_cval next)->
  I.Holds C M H (BS.B.addConstant ci env)next.
Proof.
  intros env model ci next old hd hn hg hs hstruct hwf;constructor.
  - apply BP.ordinary_whole;[exact(I.whole C M H env model old)|exact hn].
  - apply BP.ordinary_dependency;[exact hn|exact(I.dependency C M H env model old)].
  - eapply P0.ordinary_agreement;[exact(I.agreement C M H env model old)|exact hn|exact hg].
  - exact hs.
  - exact(I.table_scope C M H env model old).
  - intros c cv mi rp rules hf;destruct(Env_find_prepend_inv env ci _ c hf)as[[he hc]|[he hc]].
    + subst ci;discriminate.
    + exact(I.rules C M H env model old c cv mi rp rules hc).
  - intros c cv mi rp rules hf;destruct(Env_find_prepend_inv env ci _ c hf)as[[he hc]|[he hc]].
    + subst ci;discriminate.
    + exact(I.rhs C M H env model old c cv mi rp rules hc).
  - exact hstruct.
  - exact hwf.
  - eapply SourceDataInvariant.grows_existing;[exact hg| |exact(I.data C M H env model old)].
    intros n found hf hnone;destruct(Env_find_prepend_inv env ci found n hf)as[[he hc]|[he hc]].
    + subst found;destruct ci;try exact Logic.I;discriminate.
    + rewrite hnone in hc;discriminate.
  - eapply SourceRecursorEvidence.extend;[exact(SourceModelExtension.grows _ _ _ _ hg)|exact(I.recursors C M H env model old)|].
    intros n cv mi rp rules hnone hf;destruct(Env_find_prepend_inv env ci _ n hf)as[[he hc]|[he hc]].
    + subst ci;discriminate.
    + rewrite hnone in hc;discriminate.
Qed.
Definition definition:forall env(model:EnvModel env),I.Holds C M H env model->forall fuel mode pins cv value hint env',
  verifiedChecks mode=true->NatDefinitionStage.check(checkerOps(pureKnot mode fuel))pins env cv value hint=ret env'->
  {out:EnvModel env' & I.Holds C M H env' out}.
Proof.
  intros env model old fuel mode pins cv value hint env' hm hr.
  set(calls:=fun phi=>I.core C M H env model old phi fuel mode hm).
  destruct(@NatCertifiedDefinition.install V ST env model(pureKnot mode fuel)calls pins cv value hint env'
    (I.scoped C M H env model old)(I.structural C M H env model old)(I.wf C M H env model old)hr)
    as[out[hg[hs[hn hw]]]].
  destruct(NatDefinitionStage.run(checkerOps(pureKnot mode fuel))pins env cv value hint env' hr)as[hc[hh[hout rest]]].
  subst env';exists out;apply ordinary with(model:=model);try assumption;[reflexivity|].
  exact(proj1(proj2(checkConstantVal_inv _ env cv hc))).
Defined.
Definition other_value:forall env(model:EnvModel env),I.Holds C M H env model->forall fuel mode cv value ci,
  verifiedChecks mode=true->toConstantVal ci=cv->const_value ci=None->SourceOrdinaryShape.dataInfo ci=false->
  checkConstantVal(checkerOps(pureKnot mode fuel))env cv=ret tt->
  SourceValues.checkValue(checkerOps(pureKnot mode fuel))env cv value=ret tt->
  {out:EnvModel(BS.B.addConstant ci env) & I.Holds C M H (BS.B.addConstant ci env)out}.
Proof.
  intros env model old fuel mode cv value ci hm hci hn hd hc hh.
  set(calls:=fun phi=>I.core C M H env model old phi fuel mode hm).
  assert(hvalue:forall v,const_value ci=Some v->v=value)by(intros v he;rewrite hn in he;discriminate).
  destruct(@SourceValues.install_growth V ST env model(pureKnot mode fuel)calls cv value ci hci hvalue hc hh)
    as[out[hg hread]].
  exists out;apply ordinary with(model:=model);try assumption.
  - change(Name_mem(cv_name(toConstantVal ci))reservedBasisNames=false);rewrite hci.
    exact(proj1(proj2(checkConstantVal_inv _ env cv hc))).
  - apply SourceScopes.cons;[exact(I.scoped C M H env model old)|].
    exact(SourceScopes.checked(checkerOps(pureKnot mode fuel))env cv value ci hci hvalue hc hh).
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env model old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env model old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
Defined.
End Values.
End SourceInstalledValues.
Print Assumptions SourceInstalledValues.definition.
Print Assumptions SourceInstalledValues.other_value.
