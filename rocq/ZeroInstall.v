(** Complete pinned False/Empty bases, including their empty eliminators. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax Frontend EnvExtend.
Import ListNotations.
Set Implicit Arguments.
Module ZeroInstall.
Module B := BasisSyntax.
Section Models.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Lemma zeroRec_type_props : forall env (m : EnvModel env) carrier recursor ci,
  Env_find env carrier = Some ci -> cv_lparams (toConstantVal ci) = [] ->
  (forall psi, em_cval m carrier psi = empty) ->
  forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal (B.zeroRecRaw carrier recursor))) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal (B.zeroRecRaw carrier recursor)))) /\
  pt ∈ˢ interp (em_cval m) env phi rho (cv_type (toConstantVal (B.zeroRecRaw carrier recursor))).
Proof.
  intros env m carrier recursor ci hf hl hv phi rho.
  assert (hwc : forall rho, WellDenoted (em_cval m) env phi rho (EConst carrier [])).
  { intro rho'; exists ci; split; [exact hf|now rewrite hl]. }
  assert (hec : forall rho, interp (em_cval m) env phi rho (EConst carrier []) = empty).
  { intro rho'; cbn [interp]; rewrite hf; apply hv. }
  split.
  - change (WellDenoted (em_cval m) env phi rho
      (EForall (EForall (EConst carrier []) (ESort B.u))
        (EForall (EConst carrier []) (EApp (EBVar 1) (EBVar 0))))).
    split.
    + split; [apply hwc|]. rewrite hec; split; [left; exact (@empty_mem_univ V ST 0)|].
      split; intros x hx; exfalso; exact (not_mem_empty hx).
    + split; [apply IsTy_piV|]. split; [intros motive hm|intros; apply IsTy_piV].
      split; [apply hwc|]. rewrite hec; split; [left; exact (@empty_mem_univ V ST 0)|].
      split; intros x hx; exfalso; exact (not_mem_empty hx).
  - split; [apply IsTy_piV|].
    cbn [B.zeroRecRaw B.u toConstantVal cv_type interp push Level_eval].
    rewrite hf, !hv.
    apply (@Quotients.pt_mem_piV V C M H); [intros motive hm|intros; apply IsTy_piV].
    apply (@Quotients.pt_mem_piV V C M H); intros x hx; exfalso; exact (@not_mem_empty V ST x hx).
Qed.
Definition falseFormerModel env (m : EnvModel env) (fresh : Env_find env falseName = None) :
  EnvModel (B.falseFormerEnv env).
Proof.
  apply (extend_EnvModel_general env m B.falseRaw (fun _ => empty) fresh).
  - intros; reflexivity.
  - intros phi rho; split; [exact I|split; [apply IsTy_typeU|exact (@empty_mem_univ V ST 0)]].
  - intros v hv; discriminate.
  - intros; reflexivity.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition falseModel env (m : EnvModel env) (fresh : Env_find env falseName = None)
  (freshRec : Env_find (B.falseFormerEnv env) falseRecName = None) : EnvModel (B.falseInstalledEnv env).
Proof.
  pose (mf := @falseFormerModel env m fresh).
  apply (extend_EnvModel_general (B.falseFormerEnv env) mf B.falseRecRaw (fun _ => pt) freshRec).
  - intros; reflexivity.
  - apply (@zeroRec_type_props (B.falseFormerEnv env) mf falseName falseRecName B.falseRaw);
      reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
Definition emptyFormerModel env (m : EnvModel env) (fresh : Env_find env emptyName = None) :
  EnvModel (B.emptyFormerEnv env).
Proof.
  apply (extend_EnvModel_general env m B.emptyRaw (fun _ => empty) fresh).
  - intros; reflexivity.
  - intros phi rho; split; [exact I|split; [apply IsTy_typeU|exact (empty_mem_typeU 1)]].
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intros; reflexivity.
  - intro he; discriminate.
Defined.
Definition emptyModel env (m : EnvModel env) (fresh : Env_find env emptyName = None)
  (freshRec : Env_find (B.emptyFormerEnv env) emptyRecName = None) : EnvModel (B.emptyInstalledEnv env).
Proof.
  pose (me := @emptyFormerModel env m fresh).
  apply (extend_EnvModel_general (B.emptyFormerEnv env) me B.emptyRecRaw (fun _ => pt) freshRec).
  - intros; reflexivity.
  - apply (@zeroRec_type_props (B.emptyFormerEnv env) me emptyName emptyRecName B.emptyRaw);
      reflexivity.
  - intros v hv; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
  - intro he; discriminate.
Defined.
End Models.
End ZeroInstall.
Print Assumptions ZeroInstall.falseModel.
Print Assumptions ZeroInstall.emptyModel.
