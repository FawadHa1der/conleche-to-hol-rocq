(** The actual trustCompiler axiom branch is realized by the stored
    True.intro value. Its accepted pins suffice; no new semantic axiom or
    unchecked trustCompiler witness is introduced. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  BlockInstall SourceAxiomPins SourceTrustStage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrustCompilerModel.
Module T:=SourceTrustStage.
Module A:=SourceAxiomPins.
Theorem pins : forall env cv,T.trustCompilerOk env cv=true ->
  cv=T.trustCompilerA /\exists caps,
    Env_find env T.trueName=Some(CIInd T.trueCvA caps) /\
    Env_find env T.trueIntroName=Some(CICtor T.trueIntroCvA 0 0).
Proof.
  intros env cv h;unfold T.trustCompilerOk in h;apply andb_true_iff in h as[hh hc].
  apply A.matchesPin_spec in hc;split;[exact hc|].
  apply andb_true_iff in hh as[ht hi].
  destruct(Env_find env T.trueName)as[ci|]eqn:hfind;[destruct ci|];try discriminate.
  apply A.matchesPin_spec in ht;subst val.
  destruct(Env_find env T.trueIntroName)as[ci|]eqn:hintro;[destruct ci|];try discriminate.
  destruct numParams,numFields;try discriminate;apply A.matchesPin_spec in hi;subst val.
  exists caps;auto.
Qed.
Section Model.
Context {V : Type} `{ST:SetTheory V}.
Variable(env:Env)(m:EnvModel env).
Definition pinnedModel(fresh:Env_find env T.trustCompilerName=None)
  (hintro:Env_find env T.trueIntroName=Some(CICtor T.trueIntroCvA 0 0)):
  EnvModel(mkEnv(CIAxiom T.trustCompilerA::env_consts env)(env_tables env)).
Proof.
  apply(extend_EnvModel_general env m(CIAxiom T.trustCompilerA)
    (fun phi=>em_cval m T.trueIntroName phi)fresh).
  - intros psi psi' he;apply em_cval_congr;exact he.
  - intros phi rho.
    pose proof(@em_type_ok V ST env m T.trueIntroName(CICtor T.trueIntroCvA 0 0)hintro phi rho[]eq_refl)
      as[hw[ht hv]].
    pose proof(proj2(@em_mem V ST env m(CICtor T.trueIntroCvA 0 0)
      (proj1(@Env_find_In env T.trueIntroName _ hintro))phi rho))as hm.
    split;[exact hw|split;[exact ht|exact hm]].
  - intros v he;discriminate.
  - intro he;discriminate.
  - intro he;discriminate.
  - intro he;discriminate.
Defined.
Definition model : forall cv,Env_find env(cv_name cv)=None ->T.trustCompilerOk env cv=true ->
  {out:EnvModel(mkEnv(CIAxiom cv::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom cv::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros cv fresh hok;destruct(pins env cv hok)as[-> hp].
  assert(hintro:Env_find env T.trueIntroName=Some(CICtor T.trueIntroCvA 0 0))by(destruct hp as[caps[ht hi]];exact hi).
  exists(pinnedModel fresh hintro).
  eapply EnvironmentGrowth.grows_step;[constructor|exact fresh].
Defined.
End Model.
End SourceTrustCompilerModel.
Print Assumptions SourceTrustCompilerModel.model.
