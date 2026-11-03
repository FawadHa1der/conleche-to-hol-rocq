(** Nat computation survives the actual accepted declaration fold.
    The final model is constructed by MainTheorem; no final-model or reduction
    equation is supplied as an assumption. Later arguments may use any newly
    installed constants. The scope is the current declaration checker. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge NatModel Syntax Denotes Semantics BasisSyntax
  Frontend NatInstall NatIota EnvironmentGrowth MainTheorem PlainRule NatIotaExecution MajorPreparation BlockInstall.
Import ListNotations.
Set Implicit Arguments.
Module NatAfterDeclarations.
Module B := BasisSyntax.
Section Preservation.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable env : Env.
Variable m : EnvModel env.
Variable (fresh : Env_find env natName = None)
  (freshZero : Env_find env natZeroName = None)
  (freshSucc : Env_find env natSuccName = None)
  (freshRec : Env_find env natRecName = None).
Let natModel := @NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec.
Variable (fuel : nat) (mode : CheckMode) (ds : list Declaration) (envFinal : Env).
Hypothesis checked : checkDeclsPure_go fuel mode (B.natInstalledEnv env) ds = inr envFinal.
Definition finalModel : EnvModel envFinal :=
  @checkDeclsPure_go_preserves V C M H fuel mode ds (B.natInstalledEnv env) envFinal natModel checked.
Lemma final_growth : EnvironmentGrowth.Grows (B.natInstalledEnv env) (em_cval natModel)
  envFinal (em_cval finalModel).
Proof. apply checkDeclsPure_go_preserves_growth. Qed.
Lemma preserves : forall n ci,
  Env_find (B.natInstalledEnv env) n = Some ci ->
  Env_find envFinal n = Some ci /\ forall phi, em_cval finalModel n phi = em_cval natModel n phi.
Proof. intros; eapply EnvironmentGrowth.grows_find_value; [exact final_growth|eassumption]. Qed.
Theorem zero_reduction : forall phi Gamma l motive z s,
  RedSem finalModel phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []])
    (mkAppN (instL [uParamName] [l] NatIota.zeroRhs) [motive;z;s]).
Proof.
  intros; destruct (@preserves natName B.natRaw eq_refl) as [hn vn].
  destruct (@preserves natZeroName B.natZeroRaw eq_refl) as [hz vz].
  destruct (@preserves natSuccName B.natSuccRaw eq_refl) as [hs vs].
  destruct (@preserves natRecName B.natRecRaw eq_refl) as [hr vr].
  apply (@NatIota.zero_red_sound V C M H envFinal finalModel); assumption.
Qed.
Theorem succ_reduction : forall phi Gamma l motive z s n,
  RedSem finalModel phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n])
    (mkAppN (instL [uParamName] [l] NatIota.succRhs) [motive;z;s;n]).
Proof.
  intros; destruct (@preserves natName B.natRaw eq_refl) as [hn vn].
  destruct (@preserves natZeroName B.natZeroRaw eq_refl) as [hz vz].
  destruct (@preserves natSuccName B.natSuccRaw eq_refl) as [hs vs].
  destruct (@preserves natRecName B.natRecRaw eq_refl) as [hr vr].
  apply (@NatIota.succ_red_sound V C M H envFinal finalModel); assumption.
Qed.
Theorem zero_contract : forall phi,
  PlainRule.Law (em_cval finalModel) envFinal phi
    (cv_type (toConstantVal B.natRecRaw)) (cv_type (toConstantVal B.natZeroRaw)) NatIota.zeroRhs
    (@NatValues.natRecV V C M H (phi uParamName)) (P.empty C M)
    (@NatIota.zeroTower V C M H (phi uParamName)) 3 3 0 0.
Proof.
  intro phi; eapply EnvironmentGrowth.grows_rule; [exact final_growth|].
  apply (@NatIota.zero_rule_law V C M H (B.natInstalledEnv env) natModel); reflexivity.
Qed.
Theorem succ_contract : forall phi,
  PlainRule.Law (em_cval finalModel) envFinal phi
    (cv_type (toConstantVal B.natRecRaw)) (cv_type (toConstantVal B.natSuccRaw)) NatIota.succRhs
    (@NatValues.natRecV V C M H (phi uParamName)) (@NatValues.natSuccV V C M H)
    (@NatIota.succTower V C M H (phi uParamName)) 3 3 0 1.
Proof.
  intro phi; eapply EnvironmentGrowth.grows_rule; [exact final_growth|].
  apply (@NatIota.succ_rule_law V C M H (B.natInstalledEnv env) natModel); reflexivity.
Qed.
Theorem zero_execution_sound : forall calls depth phi Gamma l motive z s reduct,
  MajorPreparation.runIota ModeVerified calls envFinal depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
      BlockInstallation.ret (Some reduct) ->
  RedSem finalModel phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) reduct.
Proof.
  intros calls depth phi Gamma l motive z s reduct h.
  rewrite NatIotaExecution.zero_run_in_environment in h.
  - inversion h; subst reduct; apply zero_reduction.
  - exact (proj1 (@preserves natName B.natRaw eq_refl)).
  - exact (proj1 (@preserves natZeroName B.natZeroRaw eq_refl)).
  - exact (proj1 (@preserves natRecName B.natRecRaw eq_refl)).
Qed.
Theorem succ_execution_sound : forall calls depth phi Gamma l motive z s n reduct,
  MajorPreparation.runIota ModeVerified calls envFinal depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
      BlockInstallation.ret (Some reduct) ->
  RedSem finalModel phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) reduct.
Proof.
  intros calls depth phi Gamma l motive z s n reduct h.
  rewrite NatIotaExecution.succ_run_in_environment in h.
  - inversion h; subst reduct; apply succ_reduction.
  - exact (proj1 (@preserves natName B.natRaw eq_refl)).
  - exact (proj1 (@preserves natSuccName B.natSuccRaw eq_refl)).
  - exact (proj1 (@preserves natRecName B.natRecRaw eq_refl)).
Qed.
End Preservation.
End NatAfterDeclarations.
Print Assumptions NatAfterDeclarations.zero_reduction.
Print Assumptions NatAfterDeclarations.succ_reduction.
Print Assumptions NatAfterDeclarations.succ_contract.
Print Assumptions NatAfterDeclarations.succ_execution_sound.
