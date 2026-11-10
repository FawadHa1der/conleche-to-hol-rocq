(** The basis stage exposes its actual constructed model and growth proof
    together, so opaque identities and raw support can be composed without
    relying on proof-dependent elimination of a previous sigma result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall SourceScopes EnvironmentGrowth NatEquationInvariant NatWfInvariant
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceBasisPreservation
  SourcePartialInvariant SourceInstalledInvariant SourceModelExtension SourceDataInvariant
  SourceRecursorEvidence SourceBasisRecursorEvidence CachedPartialScopes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledBasisGrowth.
Import BlockInstallation.
Module I:=SourceInstalledInvariant.
Module BS:=SourceBasisStage.
Module BF:=SourceBasisFacts.
Module BP:=SourceBasisPreservation.
Module P0:=SourcePartialInvariant.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition install:forall env(model:EnvModel env),I.Holds C M H env model->forall kind out,
  BS.check env kind=ret out->{outModel:EnvModel out & I.Holds C M H out outModel /\
    EnvironmentGrowth.Grows env(em_cval model)out(em_cval outModel)}.
Proof.
  intros env model old kind out hr;destruct(BS.run env kind out hr)as[hp[hf ->]].
  set(next:=BS.installed env(BS.declarations kind)).
  set(nextModel:=BS.installedModel C M H env model kind hp hf).
  pose proof(BS.growth C M H env model kind hp hf)as hg.
  assert(hw:BF.Whole next)by(apply BP.whole;[exact(I.whole C M H env model old)|exact hf]).
  assert(hdep:BF.Loaded next BasisQuot->BF.Loaded next BasisEq).
  { apply BP.basis_dependency;[exact(I.whole C M H env model old)|exact hp|exact hf|exact(I.dependency C M H env model old)]. }
  assert(ha:P0.Agreement C M H next(em_cval nextModel)).
  { intros c ci hfind hbase phi;destruct(BP.installed_inv _ env c ci hfind)as[hi|hold].
    - destruct(@Env_find_In _ c ci hfind)as[_ <-];apply BF.installed_value;exact hi.
    - transitivity(em_cval model c phi);[exact(proj2(EnvironmentGrowth.grows_find_value hg c hold)phi)|].
      exact(I.agreement C M H env model old c ci hold hbase phi). }
  exists nextModel;split;[|exact hg];constructor.
  - exact hw.
  - exact hdep.
  - exact ha.
  - apply BP.scoped;exact(I.scoped C M H env model old).
  - intros table hin;apply(I.table_scope C M H env model old table);rewrite <-(BP.installed_tables(BS.declarations kind)env);exact hin.
  - intros c cv mi rp rules hfind;destruct(BP.installed_inv _ env c _ hfind)as[hi|hold].
    + destruct(@Env_find_In _ c _ hfind)as[_ <-];exact(CachedPartialScopes.basis_rules _ _ _ _ _(BF.declarations_basis kind _ hi)).
    + exact(I.rules C M H env model old c cv mi rp rules hold).
  - intros c cv mi rp rules hfind;destruct(BP.installed_inv _ env c _ hfind)as[hi|hold].
    + destruct(@Env_find_In _ c _ hfind)as[_ <-];exact(CachedPartialScopes.basis_rhs _ _ _ _ _(BF.declarations_basis kind _ hi)).
    + exact(I.rhs C M H env model old c cv mi rp rules hold).
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env model old)].
    intros c hc hs;exact(P0.basis_stored_reflect env kind c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env model old)].
    intros c hc hs;exact(P0.basis_stored_reflect env kind c hs).
  - eapply SourceDataInvariant.grows_existing;[exact hg| |exact(I.data C M H env model old)].
    intros n ci hfind hnone;destruct(BP.installed_inv _ env n ci hfind)as[hi|hold];[|rewrite hnone in hold;discriminate].
    pose proof(BF.declarations_reserved kind ci hi)as reserved;destruct ci;try exact Logic.I;exact reserved.
  - eapply SourceRecursorEvidence.extend;[exact(SourceModelExtension.grows _ _ _ _ hg)|exact(I.recursors C M H env model old)|].
    intros n cv mi rp rules hnone hfind;destruct(BP.installed_inv _ env n _ hfind)as[hi|hold];[|rewrite hnone in hold;discriminate].
    apply(SourceBasisRecursorEvidence.entry C M H next(em_cval nextModel)hw hdep ha n cv mi rp rules hfind).
    destruct(@Env_find_In _ n _ hfind)as[_ <-];exact(BF.declarations_basis kind _ hi).
Defined.
End Basis.
End SourceInstalledBasisGrowth.
Print Assumptions SourceInstalledBasisGrowth.install.
