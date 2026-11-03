(** Both quotient rule contracts survive the actual accepted declaration fold.
    The final model and its preservation are constructed, not assumed. This
    uses the current declaration checker; source-knot integration is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax Frontend QuotInstall QuotIota QuotIotaSound EnvironmentGrowth MainTheorem PlainRule.
Import ListNotations.
Set Implicit Arguments.
Module QuotAfterDeclarations.
Module B := BasisSyntax.
Module Q := Quotients.
Section Preservation.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable env : Env.
Variable m : EnvModel env.
Variable (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None)
  (freshInd : Env_find (B.quotLiftEnv env) quotIndName = None)
  (freshSound : Env_find (B.quotIndEnv env) quotSoundName = None).
Let quotModel := @QuotInstall.soundModel V C M H env m eqPin fresh freshMk freshLift freshInd freshSound.
Variable (fuel : nat) (mode : CheckMode) (ds : list Declaration) (envFinal : Env).
Hypothesis checked : checkDeclsPure_go fuel mode (B.quotInstalledEnv env) ds = inr envFinal.
Definition finalModel : EnvModel envFinal :=
  @checkDeclsPure_go_preserves V C M H fuel mode ds (B.quotInstalledEnv env) envFinal quotModel checked.
Lemma final_growth : EnvironmentGrowth.Grows (B.quotInstalledEnv env) (em_cval quotModel)
  envFinal (em_cval finalModel).
Proof. apply checkDeclsPure_go_preserves_growth. Qed.
Lemma preserves : forall n ci,
  Env_find (B.quotInstalledEnv env) n = Some ci ->
  Env_find envFinal n = Some ci /\ forall phi, em_cval finalModel n phi = em_cval quotModel n phi.
Proof. intros; eapply EnvironmentGrowth.grows_find_value; [exact final_growth|eassumption]. Qed.
Theorem lift_contract : forall phi,
  PlainRule.Law (em_cval finalModel) envFinal phi
    (cv_type (toConstantVal B.quotLiftStored)) (cv_type (toConstantVal B.quotMkRaw)) QuotIota.liftRhs
    (@Q.quotLiftV V C M H (phi uParamName) (phi vParamName))
    (@Q.quotMkV V C M H (phi uParamName))
    (@QuotIota.liftTower V C M H (phi uParamName) (phi vParamName)) 5 5 2 1.
Proof.
  intro phi; eapply EnvironmentGrowth.grows_rule; [exact final_growth|].
  apply (@QuotIota.lift_rule_law V C M H (B.quotInstalledEnv env) quotModel);
    try reflexivity; exact eqPin.
Qed.
Theorem ind_contract : forall phi,
  PlainRule.Law (em_cval finalModel) envFinal phi
    (cv_type (toConstantVal B.quotIndStored)) (cv_type (toConstantVal B.quotMkRaw)) QuotIota.indRhs
    (@Q.quotIndV V C M) (@Q.quotMkV V C M H (phi uParamName))
    (@QuotIota.indTower V C M H (phi uParamName)) 4 4 2 1.
Proof.
  intro phi; eapply EnvironmentGrowth.grows_rule; [exact final_growth|].
  apply (@QuotIota.ind_rule_law V C M H (B.quotInstalledEnv env) quotModel);
    try reflexivity; exact eqPin.
Qed.
Theorem lift_reduction_pos : forall phi Gamma u v u' A R D f h A' R' a,
  RedSem finalModel phi Gamma
    (mkAppN (EConst quotLiftName [LSucc u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])
    (mkAppN (instL [uParamName;vParamName] [LSucc u;v] QuotIota.liftRhs) [A;R;D;f;h;a]).
Proof.
  intros; destruct (@preserves quotName B.quotRaw eq_refl) as [hq vq].
  destruct (@preserves quotMkName B.quotMkRaw eq_refl) as [hm vm].
  destruct (@preserves quotLiftName B.quotLiftStored eq_refl) as [hl vl].
  destruct (@preserves quotIndName B.quotIndStored eq_refl) as [hi vi].
  destruct (@preserves quotSoundName B.quotSoundRaw eq_refl) as [hs vs].
  destruct (@preserves eqName eqCI eqPin) as [he ve].
  apply (@QuotIotaSound.lift_red_sound_pos V C M H envFinal finalModel); assumption.
Qed.
Theorem ind_reduction : forall phi Gamma u args reduct,
  RedSem finalModel phi Gamma (mkAppN (EConst quotIndName [u]) args) reduct.
Proof.
  intros; destruct (@preserves quotIndName B.quotIndStored eq_refl) as [hi vi].
  apply (@QuotIotaSound.ind_red_sound V C M H envFinal finalModel); assumption.
Qed.
End Preservation.
End QuotAfterDeclarations.
Print Assumptions QuotAfterDeclarations.lift_contract.
Print Assumptions QuotAfterDeclarations.ind_contract.
Print Assumptions QuotAfterDeclarations.lift_reduction_pos.
