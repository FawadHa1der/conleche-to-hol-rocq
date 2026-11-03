(** Complete pinned Quot installation from derived semantic values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes
  Semantics BasisSyntax Frontend EnvExtend QuotInterpretation.
Import ListNotations.
Set Implicit Arguments.
Module QuotInstall.
Module B := BasisSyntax.
Module Q := Quotients.
Module I := QuotInterpretation.
Section Models.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition quotModel env (m : EnvModel env)
  (fresh : Env_find env quotName = None) : EnvModel (B.quotFormerEnv env).
Proof.
  apply (extend_EnvModel_general env m B.quotRaw
    (fun psi => @Q.quotV V C M H (psi uParamName)) fresh).
  - intros psi psi' he; now rewrite (he uParamName).
  - intros phi rho.
    destruct (@I.quot_signature_wellDenoted V C M H env m phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply I.quot_value_in_pinned_type.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition mkModel env (m : EnvModel env)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None) : EnvModel (B.quotMkEnv env).
Proof.
  pose (mq := @quotModel env m fresh).
  apply (extend_EnvModel_general (B.quotFormerEnv env) mq B.quotMkRaw
    (fun psi => @Q.quotMkV V C M H (psi uParamName)) freshMk).
  - intros psi psi' he; now rewrite (he uParamName).
  - intros phi rho.
    destruct (@I.mk_signature_wellDenoted V C M H (B.quotFormerEnv env) mq eq_refl phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.mk_value_in_pinned_type V C M H (B.quotFormerEnv env) mq); reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition liftModel env (m : EnvModel env) (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None) : EnvModel (B.quotLiftEnv env).
Proof.
  pose (mm := @mkModel env m fresh freshMk).
  apply (extend_EnvModel_general (B.quotMkEnv env) mm B.quotLiftStored
    (fun psi => @Q.quotLiftV V C M H (psi uParamName) (psi vParamName)) freshLift).
  - intros psi psi' he; now rewrite (he uParamName), (he vParamName).
  - intros phi rho.
    destruct (@I.lift_signature_wellDenoted V C M H (B.quotMkEnv env) mm eq_refl eqPin phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.lift_value_in_pinned_type V C M H (B.quotMkEnv env) mm); try reflexivity; exact eqPin.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition indModel env (m : EnvModel env) (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None)
  (freshInd : Env_find (B.quotLiftEnv env) quotIndName = None) : EnvModel (B.quotIndEnv env).
Proof.
  pose (ml := @liftModel env m eqPin fresh freshMk freshLift).
  apply (extend_EnvModel_general (B.quotLiftEnv env) ml B.quotIndStored
    (fun _ => @Q.quotIndV V C M) freshInd).
  - intros; reflexivity.
  - intros phi rho.
    destruct (@I.ind_signature_wellDenoted V C M H (B.quotLiftEnv env) ml eq_refl eq_refl phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.ind_value_in_pinned_type V C M H (B.quotLiftEnv env) ml); reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition soundModel env (m : EnvModel env) (eqPin : Env_find env eqName = Some eqCI)
  (fresh : Env_find env quotName = None)
  (freshMk : Env_find (B.quotFormerEnv env) quotMkName = None)
  (freshLift : Env_find (B.quotMkEnv env) quotLiftName = None)
  (freshInd : Env_find (B.quotLiftEnv env) quotIndName = None)
  (freshSound : Env_find (B.quotIndEnv env) quotSoundName = None) : EnvModel (B.quotInstalledEnv env).
Proof.
  pose (mi := @indModel env m eqPin fresh freshMk freshLift freshInd).
  apply (extend_EnvModel_general (B.quotIndEnv env) mi B.quotSoundRaw
    (fun _ => @Q.quotSoundV V C M) freshSound).
  - intros; reflexivity.
  - intros phi rho.
    destruct (@I.sound_signature_wellDenoted V C M H (B.quotIndEnv env) mi eq_refl eq_refl eqPin phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.sound_value_in_pinned_type V C M H (B.quotIndEnv env) mi); try reflexivity; exact eqPin.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
End Models.
End QuotInstall.
Print Assumptions QuotInstall.soundModel.
