(** Install the actual four-constant Nat basis using its constructed model.
    The semantic witnesses are computed, not supplied by the caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Syntax
  Denotes Semantics BasisSyntax BuiltinInterpretation EnvExtend.
Import ListNotations.
Set Implicit Arguments.
Module NatInstall.
Module B := BasisSyntax.
Module N := NatValues.
Definition add := B.addConstant.
Definition natEnv := B.natFormerEnv.
Definition zeroEnv := B.natZeroEnv.
Definition succEnv := B.natSuccEnv.
Definition recEnv := B.natInstalledEnv.
Section Models.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.

Definition natModel env (m : EnvModel env)
  (fresh : Env_find env natName = None) : EnvModel (natEnv env).
Proof.
  apply (extend_EnvModel_general env m B.natRaw (fun _ => Ordinals.omega C M) fresh).
  - intros; reflexivity.
  - intros phi rho; split; [exact I|split; [apply IsTy_typeU|]].
    apply (@N.omega_mem_typeU V C M H 1); discriminate.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Lemma natModel_value : forall env m fresh psi,
  em_cval (@natModel env m fresh) natName psi = Ordinals.omega C M.
Proof. reflexivity. Qed.

Definition zeroModel env (m : EnvModel env) (fresh : Env_find env natName = None)
  (freshZero : Env_find (natEnv env) natZeroName = None) : EnvModel (zeroEnv env).
Proof.
  apply (extend_EnvModel_general (natEnv env) (@natModel env m fresh)
    B.natZeroRaw (fun _ => P.empty C M) freshZero).
  - intros; reflexivity.
  - intros phi rho; split.
    + exists B.natRaw; split; reflexivity.
    + cbn [B.natZeroRaw B.natT toConstantVal cv_type interp].
      change (IsTy (Ordinals.omega C M) /\ P.empty C M ∈ˢ Ordinals.omega C M).
      split; [apply N.IsTy_omega|apply (Ordinals.empty_mem_omega M H)].
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Lemma zeroModel_nat : forall env m fresh freshZero psi,
  em_cval (@zeroModel env m fresh freshZero) natName psi = Ordinals.omega C M.
Proof. reflexivity. Qed.
Lemma zeroModel_zero : forall env m fresh freshZero psi,
  em_cval (@zeroModel env m fresh freshZero) natZeroName psi = P.empty C M.
Proof. reflexivity. Qed.

Definition succModel env (m : EnvModel env) (fresh : Env_find env natName = None)
  (freshZero : Env_find (natEnv env) natZeroName = None)
  (freshSucc : Env_find (zeroEnv env) natSuccName = None) : EnvModel (succEnv env).
Proof.
  apply (extend_EnvModel_general (zeroEnv env) (@zeroModel env m fresh freshZero)
    B.natSuccRaw (fun _ => @N.natSuccV V C M H) freshSucc).
  - intros; reflexivity.
  - intros phi rho; split.
    + split.
      * exists B.natRaw; split; reflexivity.
      * split.
        -- change (IsTy (Ordinals.omega C M)); apply N.IsTy_omega.
        -- split; intros n hn.
           ++ exists B.natRaw; split; reflexivity.
           ++ change (IsTy (Ordinals.omega C M)); apply N.IsTy_omega.
    + change (IsTy (piV (Ordinals.omega C M) (fun _ => Ordinals.omega C M)) /\
        @N.natSuccV V C M H ∈ˢ piV (Ordinals.omega C M) (fun _ => Ordinals.omega C M)).
      split; [apply IsTy_piV|apply N.natSuccV_mem].
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Lemma succModel_nat : forall env m fresh freshZero freshSucc psi,
  em_cval (@succModel env m fresh freshZero freshSucc) natName psi = Ordinals.omega C M.
Proof. reflexivity. Qed.
Lemma succModel_zero : forall env m fresh freshZero freshSucc psi,
  em_cval (@succModel env m fresh freshZero freshSucc) natZeroName psi = P.empty C M.
Proof. reflexivity. Qed.
Lemma succModel_succ : forall env m fresh freshZero freshSucc psi,
  em_cval (@succModel env m fresh freshZero freshSucc) natSuccName psi = @N.natSuccV V C M H.
Proof. reflexivity. Qed.

Definition recModel env (m : EnvModel env) (fresh : Env_find env natName = None)
  (freshZero : Env_find (natEnv env) natZeroName = None)
  (freshSucc : Env_find (zeroEnv env) natSuccName = None)
  (freshRec : Env_find (succEnv env) natRecName = None) : EnvModel (recEnv env).
Proof.
  pose (ms := @succModel env m fresh freshZero freshSucc).
  apply (extend_EnvModel_general (succEnv env) ms B.natRecRaw
    (fun psi => @N.natRecV V C M H (psi uParamName)) freshRec).
  - intros psi psi' he; now rewrite (he uParamName).
  - intros phi rho; split.
    + apply (@BuiltinInterpretation.natRec_type_wellDenoted V C M H (succEnv env) (em_cval ms));
        try reflexivity.
    + split; [apply IsTy_piV|].
      apply (@BuiltinInterpretation.natRec_value_in_pinned_type V C M H (succEnv env) (em_cval ms));
        try reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
End Models.
End NatInstall.
Print Assumptions NatInstall.recModel.
