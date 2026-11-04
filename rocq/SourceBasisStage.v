(** Exact pure basis installation from Kernel/Checker.lean. The quotient
    prerequisite is tested before the duplicate-checked dependency-order
    fold. This module does not use the legacy Frontend.checkDecl. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax SyntaxEquality
  Denotes Semantics BasisSyntax BlockInstall EnvExtend EnvironmentGrowth
  ZeroInstall EqInstall NatInstall QuotInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisStage.
Import BlockInstallation.
Module B:=BasisSyntax.
Definition declarations kind := match kind with
  | BasisEq=>[B.eqRaw;B.eqReflRaw;B.eqRecStored]
  | BasisNat=>B.natBasis
  | BasisEmpty=>[B.emptyRaw;B.emptyRecRaw]
  | BasisFalse=>[B.falseRaw;B.falseRecRaw]
  | BasisQuot=>[B.quotRaw;B.quotMkRaw;B.quotLiftStored;B.quotIndStored;B.quotSoundRaw] end.
Definition installOne env ci : Result Env :=
  guard(negb(isSome(Env_find env(ci_name ci))))Invalid DuplicateName;;
  ret(B.addConstant ci env).
Fixpoint installMany env ds : Result Env :=match ds with
  | []=>ret env | ci::rest=>env'<-installOne env ci;;installMany env' rest end.
Definition prerequisite env kind :=match kind with
  | BasisQuot=>match Env_find env eqName with Some ci=>ci_eqb ci B.eqRaw|None=>false end
  | _=>true end.
Definition check env kind : Result Env :=
  guard(prerequisite env kind)Unsupported MissingContainer;;installMany env(declarations kind).
Fixpoint Fresh env ds : Prop :=match ds with
  | []=>True |ci::rest=>Env_find env(ci_name ci)=None /\Fresh(B.addConstant ci env)rest end.
Fixpoint installed env ds :=match ds with
  | []=>env |ci::rest=>installed(B.addConstant ci env)rest end.
Theorem one_run : forall env ci out,installOne env ci=ret out ->
  Env_find env(ci_name ci)=None /\out=B.addConstant ci env.
Proof.
  intros env ci out h;unfold installOne in h;apply bind_ok in h as[[][hg h]].
  apply guard_ok in hg as[hg _];destruct(Env_find env(ci_name ci));[discriminate|].
  inversion h;auto.
Qed.
Theorem many_run : forall ds env out,installMany env ds=ret out ->
  Fresh env ds /\out=installed env ds.
Proof.
  induction ds as[|ci ds ih];intros env out h;cbn[installMany]in h.
  - inversion h;split;[exact I|reflexivity].
  - apply bind_ok in h as[next[hi ht]];destruct(one_run env ci next hi)as[hf ->].
    destruct(ih _ _ ht)as[hrest ->];split;[split;assumption|reflexivity].
Qed.
Theorem run : forall env kind out,check env kind=ret out ->
  prerequisite env kind=true /\Fresh env(declarations kind) /\out=installed env(declarations kind).
Proof.
  intros env kind out h;unfold check in h;apply bind_ok in h as[[][hg h]].
  apply guard_ok in hg as[hg _];split;[exact hg|apply many_run;exact h].
Qed.
Lemma quot_prerequisite : forall env,prerequisite env BasisQuot=true ->Env_find env eqName=Some B.eqRaw.
Proof.
  intros env h;cbn[prerequisite]in h;destruct(Env_find env eqName)as[ci|]eqn:hf;[|discriminate].
  apply ci_eqb_true in h;subst ci;reflexivity.
Qed.
Section Model.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition installedModel : forall env(m:EnvModel env)kind,
  prerequisite env kind=true ->Fresh env(declarations kind) ->EnvModel(installed env(declarations kind)).
Proof.
  intros env m kind hp hf.
  destruct kind;cbn[declarations Fresh B.natBasis]in hf.
  - destruct hf as[h1[h2[h3 _]]];exact(@EqInstall.recModel V C M H env m h1 h2 h3).
  - destruct hf as[h1[h2[h3[h4 _]]]];exact(@NatInstall.recModel V C M H env m h1 h2 h3 h4).
  - destruct hf as[h1[h2 _]];exact(@ZeroInstall.emptyModel V C M H env m h1 h2).
  - destruct hf as[h1[h2 _]];exact(@ZeroInstall.falseModel V C M H env m h1 h2).
  - destruct hf as[h1[h2[h3[h4[h5 _]]]]];apply quot_prerequisite in hp.
    exact(@QuotInstall.soundModel V C M H env m hp h1 h2 h3 h4 h5).
Defined.
Theorem growth : forall env(m:EnvModel env)kind hp hf,
  EnvironmentGrowth.Grows env(em_cval m)(installed env(declarations kind))
    (em_cval(installedModel env m kind hp hf)).
Proof.
  intros env m kind hp hf;destruct kind;cbn[declarations Fresh B.natBasis]in hf.
  - destruct hf as[h1[h2[h3 hn]]];cbn[installedModel].
    repeat(eapply EnvironmentGrowth.grows_step;[|eassumption]);constructor.
  - destruct hf as[h1[h2[h3[h4 hn]]]];cbn[installedModel].
    repeat(eapply EnvironmentGrowth.grows_step;[|eassumption]);constructor.
  - destruct hf as[h1[h2 hn]];cbn[installedModel].
    repeat(eapply EnvironmentGrowth.grows_step;[|eassumption]);constructor.
  - destruct hf as[h1[h2 hn]];cbn[installedModel].
    repeat(eapply EnvironmentGrowth.grows_step;[|eassumption]);constructor.
  - destruct hf as[h1[h2[h3[h4[h5 hn]]]]];cbn[installedModel].
    repeat(eapply EnvironmentGrowth.grows_step;[|eassumption]);constructor.
Qed.
Definition model : forall env(m:EnvModel env)kind out,check env kind=ret out ->
  {outModel:EnvModel out & EnvironmentGrowth.Grows env(em_cval m)out(em_cval outModel)}.
Proof.
  intros env m kind out h;destruct(run env kind out h)as[hp[hf ->]].
  exists(installedModel env m kind hp hf);apply growth.
Defined.
End Model.
End SourceBasisStage.
Print Assumptions SourceBasisStage.model.
