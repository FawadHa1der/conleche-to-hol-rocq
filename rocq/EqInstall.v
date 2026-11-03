(** Complete three-constant equality basis model and installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax Frontend EnvExtend EqInterpretation.
Import ListNotations.
Set Implicit Arguments.
Module EqInstall.
Module B := BasisSyntax.
Module E := EqValues.
Module I := EqInterpretation.
Section Models.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition formerModel env (m : EnvModel env) (fresh : Env_find env eqName = None) :
  EnvModel (B.eqFormerEnv env).
Proof.
  apply (extend_EnvModel_general env m B.eqRaw
    (fun psi => @E.eqV V C M H (psi uParamName)) fresh).
  - intros psi psi' he; now rewrite (he uParamName).
  - intros phi rho; exact (eqCI_model_props env m phi rho).
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intros _ u phi A a b hA ha hb.
    exact (@E.eqV_app V C M H (Level_eval phi u) A a b hA ha hb).
Defined.
Definition reflModel env (m : EnvModel env) (fresh : Env_find env eqName = None)
  (freshRefl : Env_find (B.eqFormerEnv env) eqReflName = None) : EnvModel (B.eqReflEnv env).
Proof.
  pose (me := @formerModel env m fresh).
  apply (extend_EnvModel_general (B.eqFormerEnv env) me B.eqReflRaw
    (fun _ => @E.eqReflV V C M) freshRefl).
  - intros; reflexivity.
  - intros phi rho.
    destruct (@I.refl_signature_wellDenoted V C M H (B.eqFormerEnv env) me eq_refl phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.refl_value_in_pinned_type V C M H (B.eqFormerEnv env) me); reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition recModel env (m : EnvModel env) (fresh : Env_find env eqName = None)
  (freshRefl : Env_find (B.eqFormerEnv env) eqReflName = None)
  (freshRec : Env_find (B.eqReflEnv env) eqRecName = None) : EnvModel (B.eqInstalledEnv env).
Proof.
  pose (mr := @reflModel env m fresh freshRefl).
  apply (extend_EnvModel_general (B.eqReflEnv env) mr B.eqRecStored
    (fun psi => @E.eqRecV V C M H (psi uParamName) (psi B.u1Name)) freshRec).
  - intros psi psi' he; now rewrite (he uParamName), (he B.u1Name).
  - intros phi rho.
    destruct (@I.rec_signature_wellDenoted V C M H (B.eqReflEnv env) mr eq_refl eq_refl phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    apply (@I.rec_value_in_pinned_type V C M H (B.eqReflEnv env) mr); reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
End Models.
End EqInstall.
Print Assumptions EqInstall.recModel.
