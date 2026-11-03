(** Stored syntax depends only on its declared universe parameters. This
    bridges preserving source substitution with the restricted semantic call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  BlockHoleFacts OpenSyntaxFacts SourceConstants LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLevelSupport.
Import BlockInstallation BlockPositivity OpenSyntaxFacts.
Lemma name_member : forall ps n, In n ps -> Name_mem n ps=true.
Proof. induction ps; intros n h; [contradiction|destruct h as [<-|h]; cbn [Name_mem]; [rewrite Name_eqb_refl; reflexivity|rewrite (IHps n h),Bool.orb_true_r; reflexivity]]. Qed.
Lemma substitutions_agree : forall ps us phi, length ps=length us -> forall n, In n ps ->
  UniverseCompare.substFn phi ps us n=Level_substFn phi ps us n.
Proof. intros; unfold UniverseCompare.substFn,Level_substFn; rewrite substGo_defined by (assumption || apply name_member; assumption); reflexivity. Qed.
Lemma identity : forall ps e, allLevelParamsDefined ps e=true -> instL ps (map LParam ps) e=e.
Proof.
  intros; rewrite <-(instantiateLevels_defined e ps (map LParam ps) ltac:(rewrite length_map; reflexivity) H).
  apply BlockHoleFacts.instantiateLevels_identity.
Qed.
Lemma restrict_congr : forall ps phi psi,
  (forall n, In n ps -> phi n=psi n) -> forall n,
  Level_substFn phi ps (map LParam ps) n=Level_substFn psi ps (map LParam ps) n.
Proof.
  induction ps as [|p ps ih]; intros phi psi he n; unfold Level_substFn; cbn [map Level_subst_go]; [reflexivity|].
  destruct(Name_eqb p n) eqn:hn.
  - apply Name_eqb_eq in hn; subst n; apply he; left; reflexivity.
  - apply ih; intros x hx; apply he; right; exact hx.
Qed.
Section Readings.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env).
Theorem reading : forall ps e phi psi rho,
  allLevelParamsDefined ps e=true -> (forall n, In n ps -> phi n=psi n) ->
  interp (em_cval m) env phi rho e=interp (em_cval m) env psi rho e.
Proof.
  intros ps e phi psi rho hd he.
  rewrite <-(identity ps e hd) at 1 2.
  rewrite !(@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
  apply interp_phi_congr; [exact (@em_cval_congr V ST env m)|apply restrict_congr; exact he].
Qed.
Theorem raw_type : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)) ->
  forall phi rho, WellDenoted (em_cval m) env phi rho (cv_type(toConstantVal ci)) /\
    IsTy(interp (em_cval m) env phi rho (cv_type(toConstantVal ci))).
Proof.
  intros c ci hf [hd _] phi rho.
  destruct (@em_type_ok V ST env m c ci hf phi rho (map LParam(cv_lparams(toConstantVal ci)))
    ltac:(rewrite length_map; reflexivity)) as [hw [ht _]].
  rewrite identity in hw,ht by exact hd; auto.
Qed.
End Readings.
End SourceLevelSupport.
Print Assumptions SourceLevelSupport.reading.
