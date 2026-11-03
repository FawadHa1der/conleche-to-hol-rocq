(** Actual quotient firing in the source's unconditional strict-sort branch.
    No recursive callback assumption is needed for direct constructor majors.
    Prop-capable firing additionally consumes its case-3 certificates. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax Frontend BlockInstall OpenSyntaxFacts IotaExecution IotaRunFacts MajorPreparation
  QuotInstall QuotIota QuotIotaSound.
Import ListNotations.
Set Implicit Arguments.
Module QuotIotaExecution.
Import BlockInstallation.
Module B := BasisSyntax.
Definition liftRule := match B.quotLiftStored with CIRec _ _ _ (r::_) => r | _ => B.rule quotMkName 1 (EBVar 0) end.
Definition indRule := match B.quotIndStored with CIRec _ _ _ (r::_) => r | _ => B.rule quotMkName 1 (EBVar 0) end.
Definition mkMajor u A R a := mkAppN (EConst quotMkName [u]) [A;R;a].
Definition liftArgs u' A R D f h A' R' a := [A;R;D;f;h;mkMajor u' A' R' a].
Definition indArgs u' A R motive f A' R' a := [A;R;motive;f;mkMajor u' A' R' a].
Theorem lift_run_decompose : forall calls env depth u v u' A R D f h A' R' a,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotLiftName [u;v]) (liftArgs u' A R D f h A' R' a)) =
  (ok <- IotaExecution.fireCheck ModeVerified (MajorPreparation.fullOps calls) (B.quotInstalledEnv env) depth
    (toConstantVal B.quotLiftStored) 5 5 liftRule (toConstantVal B.quotMkRaw) [u;v] [u']
    (liftArgs u' A R D f h A' R' a) [A';R';a] ;;
    if ok then ret (Some (mkAppN (instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs)
      [A;R;D;f;h;a])) else ret None).
Proof. reflexivity. Qed.
Theorem ind_run_decompose : forall calls env depth u u' A R motive f A' R' a,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotIndName [u]) (indArgs u' A R motive f A' R' a)) =
  (ok <- IotaExecution.fireCheck ModeVerified (MajorPreparation.fullOps calls) (B.quotInstalledEnv env) depth
    (toConstantVal B.quotIndStored) 4 4 indRule (toConstantVal B.quotMkRaw) [u] [u']
    (indArgs u' A R motive f A' R' a) [A';R';a] ;;
    if ok then ret (Some (mkAppN (instantiateLevels [uParamName] [u] QuotIota.indRhs)
      [A;R;motive;f;a])) else ret None).
Proof. reflexivity. Qed.
Theorem lift_success_checks : forall calls env depth u v u' A R D f h A' R' a reduct,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotLiftName [u;v]) (liftArgs u' A R D f h A' R' a)) = ret (Some reduct) ->
  IotaExecution.iotaCase3 (B.quotInstalledEnv env) liftRule (toConstantVal B.quotMkRaw) [u] = true ->
  IotaRunFacts.Case3Checks (MajorPreparation.fullOps calls) (B.quotInstalledEnv env) depth
    (toConstantVal B.quotLiftStored) 5 5 liftRule (toConstantVal B.quotMkRaw) [u;v] [u']
    (liftArgs u' A R D f h A' R' a) [A';R';a] /\
  reduct = mkAppN (instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs) [A;R;D;f;h;a].
Proof.
  intros calls env depth u v u' A R D f h A' R' a reduct hr hc.
  rewrite lift_run_decompose in hr.
  apply bind_ok in hr as [ok [hfire hr]]; destruct ok; [|discriminate].
  inversion hr; subst reduct; split; [|reflexivity].
  eapply IotaRunFacts.fireCheck_success; [exact hfire|reflexivity|exact hc].
Qed.
Theorem ind_success_checks : forall calls env depth u u' A R motive f A' R' a reduct,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotIndName [u]) (indArgs u' A R motive f A' R' a)) = ret (Some reduct) ->
  IotaExecution.iotaCase3 (B.quotInstalledEnv env) indRule (toConstantVal B.quotMkRaw) [u] = true ->
  IotaRunFacts.Case3Checks (MajorPreparation.fullOps calls) (B.quotInstalledEnv env) depth
    (toConstantVal B.quotIndStored) 4 4 indRule (toConstantVal B.quotMkRaw) [u] [u']
    (indArgs u' A R motive f A' R' a) [A';R';a] /\
  reduct = mkAppN (instantiateLevels [uParamName] [u] QuotIota.indRhs) [A;R;motive;f;a].
Proof.
  intros calls env depth u u' A R motive f A' R' a reduct hr hc.
  rewrite ind_run_decompose in hr.
  apply bind_ok in hr as [ok [hfire hr]]; destruct ok; [|discriminate].
  inversion hr; subst reduct; split; [|reflexivity].
  eapply IotaRunFacts.fireCheck_success; [exact hfire|reflexivity|exact hc].
Qed.
Theorem lift_run_pos : forall calls env depth u v u' A R D f h A' R' a,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotLiftName [LSucc u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
  ret (Some (mkAppN (instantiateLevels [uParamName;vParamName] [LSucc u;v] QuotIota.liftRhs)
    [A;R;D;f;h;a])).
Proof. intros; reflexivity. Qed.
Theorem ind_run_pos : forall calls env depth u u' A R motive f A' R' a,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotIndName [LSucc u])
      [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
  ret (Some (mkAppN (instantiateLevels [uParamName] [LSucc u] QuotIota.indRhs)
    [A;R;motive;f;a])).
Proof. intros; reflexivity. Qed.
Lemma lift_levels : forall u v,
  instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs =
    instL [uParamName;vParamName] [u;v] QuotIota.liftRhs.
Proof. intros; apply OpenSyntaxFacts.instantiateLevels_defined; reflexivity. Qed.
Lemma ind_levels : forall u,
  instantiateLevels [uParamName] [u] QuotIota.indRhs = instL [uParamName] [u] QuotIota.indRhs.
Proof. intros; apply OpenSyntaxFacts.instantiateLevels_defined; reflexivity. Qed.
Section Soundness.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Theorem lift_run_pos_sound : forall calls env (m : EnvModel env)
  (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None)
  (freshInd : Env_find (B.quotLiftEnv env) quotIndName = None)
  (freshSound : Env_find (B.quotIndEnv env) quotSoundName = None)
  depth phi Gamma u v u' A R D f h A' R' a reduct,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotLiftName [LSucc u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) = ret (Some reduct) ->
  RedSem (@QuotInstall.soundModel V C M H env m eqPin fresh freshMk freshLift freshInd freshSound)
    phi Gamma (mkAppN (EConst quotLiftName [LSucc u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) reduct.
Proof.
  intros calls env m eqPin fresh freshMk freshLift freshInd freshSound depth phi Gamma u v u' A R D f h A' R' a reduct hr.
  rewrite lift_run_pos in hr; inversion hr; subst reduct.
  apply (@QuotIotaSound.lift_red_sound_pos V C M H (B.quotInstalledEnv env)
    (@QuotInstall.soundModel V C M H env m eqPin fresh freshMk freshLift freshInd freshSound));
    try reflexivity; exact eqPin.
Qed.
Theorem ind_run_sound : forall calls env (m : EnvModel env)
  (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None)
  (freshInd : Env_find (B.quotLiftEnv env) quotIndName = None)
  (freshSound : Env_find (B.quotIndEnv env) quotSoundName = None)
  depth phi Gamma u u' A R motive f A' R' a reduct,
  MajorPreparation.runIota ModeVerified calls (B.quotInstalledEnv env) depth
    (mkAppN (EConst quotIndName [u])
      [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) = ret (Some reduct) ->
  RedSem (@QuotInstall.soundModel V C M H env m eqPin fresh freshMk freshLift freshInd freshSound)
    phi Gamma (mkAppN (EConst quotIndName [u])
      [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) reduct.
Proof.
  intros; apply (@QuotIotaSound.ind_red_sound V C M H (B.quotInstalledEnv env)
    (@QuotInstall.soundModel V C M H env m eqPin fresh freshMk freshLift freshInd freshSound)); reflexivity.
Qed.
End Soundness.
End QuotIotaExecution.
Print Assumptions QuotIotaExecution.lift_run_pos_sound.
Print Assumptions QuotIotaExecution.ind_run_sound.
