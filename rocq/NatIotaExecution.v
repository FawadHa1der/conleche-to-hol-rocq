(** The source iota execution body, including actual major preparation,
    selects the stored Nat rules and satisfies their constructed semantics.
    These are direct constructor cases; this module does not assert correctness
    of the remaining recursive checker callbacks or the whole core knot. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall OpenSyntaxFacts IotaExecution MajorPreparation NatInstall NatIota.
Import ListNotations.
Set Implicit Arguments.
Module NatIotaExecution.
Import BlockInstallation.
Module B := BasisSyntax.
Theorem zero_run : forall calls env depth l motive z s,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
  ret (Some (mkAppN (instantiateLevels [uParamName] [l] NatIota.zeroRhs) [motive;z;s])).
Proof. intros; reflexivity. Qed.
Theorem succ_run : forall calls env depth l motive z s n,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
  ret (Some (mkAppN (instantiateLevels [uParamName] [l] NatIota.succRhs) [motive;z;s;n])).
Proof. intros; reflexivity. Qed.
Lemma zero_levels : forall l,
  instantiateLevels [uParamName] [l] NatIota.zeroRhs = instL [uParamName] [l] NatIota.zeroRhs.
Proof. intros; apply OpenSyntaxFacts.instantiateLevels_defined; reflexivity. Qed.
Lemma succ_levels : forall l,
  instantiateLevels [uParamName] [l] NatIota.succRhs = instL [uParamName] [l] NatIota.succRhs.
Proof. intros; apply OpenSyntaxFacts.instantiateLevels_defined; reflexivity. Qed.
Theorem zero_run_in_environment : forall calls env depth l motive z s,
  Env_find env natName = Some B.natRaw ->
  Env_find env natZeroName = Some B.natZeroRaw ->
  Env_find env natRecName = Some B.natRecRaw ->
  MajorPreparation.runIota ModeVerified calls env depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
  ret (Some (mkAppN (instantiateLevels [uParamName] [l] NatIota.zeroRhs) [motive;z;s])).
Proof.
  intros calls env depth l motive z s hn hz hr.
  cbn [MajorPreparation.runIota IotaExecution.iotaRec mkAppN getAppFn getAppArgs].
  rewrite hr.
  cbn [B.natRecRaw cv_lparams cv_type IotaExecution.peelPis isSome length Nat.eqb andb List.app Nat.add nth].
  cbn [MajorPreparation.prepareMajor MajorPreparation.majorToCtor MajorPreparation.isCtorApp
    IotaExecution.recRuleK CoreLiterals.CoreLiterals.isStrLit getAppFn].
  rewrite MajorPreparation.majorToCtor_ctor at 1 by
    (unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite hz; reflexivity).
  cbn [bind ret B.natZeroRaw].
  unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite hz; cbn [bind ret B.natZeroRaw].
  unfold IotaExecution.iotaPrepared; cbn [getAppFn]; rewrite hz.
  cbn [B.natZeroRaw B.rule find Name_eqb getAppArgs rr_ctor rr_ctorParams rr_nfields Nat.eqb length].
  rewrite Name_eqb_refl.
  cbn [B.rule rr_ctorParams rr_nfields Nat.add Nat.eqb].
  unfold IotaExecution.fireCheck, IotaExecution.iotaCase3, IotaExecution.iotaCtorNeverProp,
    IotaExecution.recFireComparands.
  cbn [IotaExecution.piResult B.natT B.rule getAppFn cv_type cv_lparams rr_fire rr_k fst map].
  rewrite hn; reflexivity.
Qed.
Theorem succ_run_in_environment : forall calls env depth l motive z s n,
  Env_find env natName = Some B.natRaw ->
  Env_find env natSuccName = Some B.natSuccRaw ->
  Env_find env natRecName = Some B.natRecRaw ->
  MajorPreparation.runIota ModeVerified calls env depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
  ret (Some (mkAppN (instantiateLevels [uParamName] [l] NatIota.succRhs) [motive;z;s;n])).
Proof.
  intros calls env depth l motive z s n hn hz hr.
  cbn [MajorPreparation.runIota IotaExecution.iotaRec mkAppN getAppFn getAppArgs].
  rewrite hr.
  cbn [B.natRecRaw cv_lparams cv_type IotaExecution.peelPis isSome length Nat.eqb andb List.app Nat.add nth].
  cbn [MajorPreparation.prepareMajor MajorPreparation.majorToCtor MajorPreparation.isCtorApp
    IotaExecution.recRuleK CoreLiterals.CoreLiterals.isStrLit getAppFn].
  rewrite MajorPreparation.majorToCtor_ctor at 1 by
    (unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite hz; reflexivity).
  cbn [bind ret B.natSuccRaw].
  unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite hz; cbn [bind ret B.natSuccRaw].
  unfold IotaExecution.iotaPrepared; cbn [getAppFn]; rewrite hz.
  cbn [B.natSuccRaw B.rule find Name_eqb getAppArgs rr_ctor rr_ctorParams rr_nfields Nat.eqb length List.app].
  assert (hzs : Name_eqb natZeroName natSuccName = false) by reflexivity.
  rewrite hzs,Name_eqb_refl.
  cbn [B.rule rr_ctorParams rr_nfields Nat.add Nat.eqb].
  unfold IotaExecution.fireCheck, IotaExecution.iotaCase3, IotaExecution.iotaCtorNeverProp,
    IotaExecution.recFireComparands.
  cbn [IotaExecution.piResult B.natT B.rule getAppFn cv_type cv_lparams rr_fire rr_k fst map].
  rewrite hn; reflexivity.
Qed.
Section Soundness.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Theorem zero_run_sound : forall calls env (m : EnvModel env)
  (fresh : Env_find env natName = None) (freshZero : Env_find env natZeroName = None)
  (freshSucc : Env_find env natSuccName = None) (freshRec : Env_find env natRecName = None)
  depth phi Gamma l motive z s reduct,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) = ret (Some reduct) ->
  RedSem (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec) phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) reduct.
Proof.
  intros calls env m fresh freshZero freshSucc freshRec depth phi Gamma l motive z s reduct h.
  rewrite zero_run in h; inversion h; subst reduct.
  apply NatIota.installed_zero_red_sound.
Qed.
Theorem succ_run_sound : forall calls env (m : EnvModel env)
  (fresh : Env_find env natName = None) (freshZero : Env_find env natZeroName = None)
  (freshSucc : Env_find env natSuccName = None) (freshRec : Env_find env natRecName = None)
  depth phi Gamma l motive z s n reduct,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) = ret (Some reduct) ->
  RedSem (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec) phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) reduct.
Proof.
  intros calls env m fresh freshZero freshSucc freshRec depth phi Gamma l motive z s n reduct h.
  rewrite succ_run in h; inversion h; subst reduct.
  apply NatIota.installed_succ_red_sound.
Qed.
End Soundness.
Theorem rejects_wrong_rec_level_arity : forall calls env depth motive z s,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName []) [motive;z;s;EConst natZeroName []]) = ret None.
Proof. reflexivity. Qed.
Theorem rejects_wrong_ctor_spine : forall calls env depth l motive z s x,
  MajorPreparation.runIota ModeVerified calls (B.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natZeroName []) x]) = ret None.
Proof. reflexivity. Qed.
End NatIotaExecution.
Print Assumptions NatIotaExecution.zero_run_sound.
Print Assumptions NatIotaExecution.succ_run_sound.
