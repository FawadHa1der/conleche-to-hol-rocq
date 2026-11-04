(** Semantic axiom installation reuses the actual checked header. Each
    source pin-specific caller supplies a constructed value and its proved
    membership; the extension adds no semantic axiom. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  BlockInstall CoreReduction SourceKnot SourceServices.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAxiomSemantic.
Import BlockInstallation CoreReduction.
Section Model.
Context{V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(r:Calls)(calls:forall phi,SourceKnot.Sound env m phi r).
Definition install : forall header(value:(Name->nat)->V),
  (forall phi psi,(forall n,phi n=psi n)->value phi=value psi) ->
  checkConstantVal(checkerOps r)env header=ret tt ->
  (forall phi rho,value phi ∈ˢ interp(em_cval m)env phi rho(cv_type header)) ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros header value congr hc hm.
  unshelve epose(out:=extend_EnvModel_general env m(CIAxiom header)value
    (proj1(checkConstantVal_inv(checkerOps r)env header hc))congr
    (fun phi rho=>conj(proj1(SourceServices.checked_type env m r calls header hc phi rho))
      (conj(proj2(SourceServices.checked_type env m r calls header hc phi rho))(hm phi rho)))_ _ _ _).
  - intros v hv;discriminate.
  - intro he;pose proof(proj1(proj2(checkConstantVal_inv(checkerOps r)env header hc)))as hn.
    change(cv_name header=falseName)in he;rewrite he in hn;vm_compute in hn;discriminate.
  - intro he;pose proof(proj1(proj2(checkConstantVal_inv(checkerOps r)env header hc)))as hn.
    change(cv_name header=emptyName)in he;rewrite he in hn;vm_compute in hn;discriminate.
  - intro he;pose proof(proj1(proj2(checkConstantVal_inv(checkerOps r)env header hc)))as hn.
    change(cv_name header=eqName)in he;rewrite he in hn;vm_compute in hn;discriminate.
  - exists out;apply EnvironmentGrowth.grows_step;[constructor|exact(proj1(checkConstantVal_inv(checkerOps r)env header hc))].
Defined.
End Model.
End SourceAxiomSemantic.
Print Assumptions SourceAxiomSemantic.install.
