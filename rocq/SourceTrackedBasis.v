(** Basis installation constructs the same checked model while retaining
    existing opaque identity certificates. No reduce operation is among
    the installed basis declarations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  EnvironmentGrowth BlockInstall SourceTrustStage SourceReduceInvariant
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceBasisPreservation
  SourceOrdinaryShape SourcePartialInvariant NatEquationInvariant NatWfInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrackedBasis.
Import BlockInstallation.
Module I:=SourcePartialInvariant.
Module BS:=SourceBasisStage.
Module BP:=SourceBasisPreservation.
Module BF:=SourceBasisFacts.
Lemma stored_reflect : forall env kind c,
  SourceTrustStage.reduceStoredOk(BS.installed env(BS.declarations kind))c=true ->
  SourceTrustStage.reduceStoredOk env c=true.
Proof.
  intros env kind c h;unfold SourceTrustStage.reduceStoredOk in *.
  destruct(Env_find(BS.installed env(BS.declarations kind))c)as[ci|]eqn:hf;[|discriminate].
  destruct(BP.installed_inv _ env c ci hf)as[hi|hold];[|rewrite hold;exact h].
  destruct kind;cbn[BS.declarations BS.B.natBasis]in hi;
    repeat(destruct hi as[hi|hi];[subst ci;try discriminate;
      unfold SourceTrustStage.reduceOpCvA in h;destruct(Name_eqb c SourceTrustStage.reduceNatName)in h;vm_compute in h;discriminate|]);contradiction.
Qed.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem step : forall env(m:EnvModel env),I.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  forall kind out,BS.check env kind=ret out ->
  exists outModel:EnvModel out,I.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m old cert kind out hr;destruct(BS.run env kind out hr)as[hp[hf ->]].
  exists(BS.installedModel C M H env m kind hp hf).
  pose proof(BS.growth C M H env m kind hp hf)as hg;split.
  - constructor.
    + apply BP.whole;[exact(I.whole C M H env m old)|exact hf].
    + apply BP.basis_dependency;[exact(I.whole C M H env m old)|exact hp|exact hf|exact(I.dependency C M H env m old)].
    + intros c ci hfind hbase phi;destruct(BP.installed_inv _ env c ci hfind)as[hi|hold].
      * destruct(@Env_find_In _ c ci hfind)as[_ <-];apply BF.installed_value;exact hi.
      * transitivity(em_cval m c phi);[exact(proj2(EnvironmentGrowth.grows_find_value hg c hold)phi)|].
        exact(I.agreement C M H env m old c ci hold hbase phi).
    + rewrite BP.installed_tables;exact(I.tables C M H env m old).
    + apply BP.shape;exact(I.shape C M H env m old).
    + apply BP.scoped;exact(I.scoped C M H env m old).
    + eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env m old)].
      intros c hc hs;exact(I.basis_stored_reflect env kind c hs).
    + eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env m old)].
      intros c hc hs;exact(I.basis_stored_reflect env kind c hs).
  - eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hc hs;exact(stored_reflect env kind c hs).
Qed.
End Models.
End SourceTrackedBasis.
Print Assumptions SourceTrackedBasis.step.
