(** Once an axiom's value is constructed, its checked header preserves
    every partial-basis checker capability. No value-checking run is
    fabricated for an axiom declaration. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  EnvironmentGrowth BlockInstall CoreReduction CoreKnot SourceKnot SourceDeclaration SourceScopes
  SourceBasisStage SourceBasisPreservation SourceOrdinaryShape SourceOrdinaryInvariant
  SourcePartialInvariant NatEquationInvariant NatWfInvariant SourceTrustStage
  SourceTrustCompilerModel SourceOfReduceModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAxiomInvariant.
Import BlockInstallation CoreReduction CoreKnot.
Module I:=SourcePartialInvariant.
Section Invariant.
Context {V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem preserves : forall env(m:EnvModel env)ops header
  (out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env))),
  I.Holds C M H env m ->checkConstantVal ops env header=ret tt ->
  EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out) ->
  I.Holds C M H(mkEnv(CIAxiom header::env_consts env)(env_tables env))out.
Proof.
  intros env m ops header out old hc hg.
  pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hn;constructor.
  - apply SourceBasisPreservation.ordinary_whole;[exact(I.whole C M H env m old)|exact hn].
  - apply SourceBasisPreservation.ordinary_dependency;[exact hn|exact(I.dependency C M H env m old)].
  - eapply I.ordinary_agreement;[exact(I.agreement C M H env m old)|exact hn|exact hg].
  - exact(I.tables C M H env m old).
  - apply SourceOrdinaryShape.cons;[exact(I.shape C M H env m old)|reflexivity].
  - apply SourceScopes.cons;[exact(I.scoped C M H env m old)|].
    split;[exact(SourceDeclaration.checked_scope ops env header hc)|intros v hv;discriminate].
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(I.structural C M H env m old)].
    intros c hc' hs;exact(SourceOrdinaryInvariant.stored_reflect env(CIAxiom header)eq_refl c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(I.wf C M H env m old)].
    intros c hc' hs;exact(SourceOrdinaryInvariant.stored_reflect env(CIAxiom header)eq_refl c hs).
Qed.
Definition trust_compiler : forall env(m:EnvModel env)ops header,
  I.Holds C M H env m ->checkConstantVal ops env header=ret tt ->
  SourceTrustStage.trustCompilerOk env header=true ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    I.Holds C M H(mkEnv(CIAxiom header::env_consts env)(env_tables env))out /\
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros env m ops header old hc ht.
  destruct(SourceTrustCompilerModel.model env m header(proj1(checkConstantVal_inv ops env header hc))ht)as[out hg].
  exists out;split;[exact(preserves env m ops header out old hc hg)|exact hg].
Defined.
Definition of_reduce : forall env(m:EnvModel env)fuel mode header,
  I.Holds C M H env m ->verifiedChecks mode=true ->
  checkConstantVal(checkerOps(pureKnot mode fuel))env header=ret tt ->
  SourceTrustStage.ofReduceAxOk env header=true ->
  SourceOfReduceModel.Identity env m(SourceTrustStage.ofReduceOp(cv_name header)) ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    I.Holds C M H(mkEnv(CIAxiom header::env_consts env)(env_tables env))out /\
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros env m fuel mode header old verified hc ht hid.
  set(calls:=fun phi=>I.core C M H env m old phi fuel mode verified).
  destruct(SourceOfReduceModel.install env m(pureKnot mode fuel)calls header hc ht hid)as[out hg].
  exists out;split;[exact(preserves env m _ header out old hc hg)|exact hg].
Defined.
End Invariant.
End SourceAxiomInvariant.
Print Assumptions SourceAxiomInvariant.of_reduce.
Print Assumptions SourceAxiomInvariant.trust_compiler.
