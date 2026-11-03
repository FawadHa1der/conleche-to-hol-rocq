(** Constructed declaration models retain existing constant interpretations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax Frontend EnvExtend NatInstall EqInstall ZeroInstall QuotInstall EnvironmentGrowth.
Import ListNotations.
Set Implicit Arguments.
Module GrowingModels.
Import EnvironmentGrowth.
Section Generic.
Context {V : Type} `{ST : SetTheory V}.
Lemma checked_growth : forall fuel env (m : EnvModel env) ci val hr hf hc hv,
  Grows env (em_cval m) (mkEnv (ci::env_consts env) (env_tables env))
    (em_cval (extend_EnvModel_checked fuel env m ci val hr hf hc hv)).
Proof. intros; eapply grows_step; [constructor|exact hf]. Qed.
Lemma sort_growth : forall fuel env (m : EnvModel env) ci hr hf hc hn,
  Grows env (em_cval m) (mkEnv (ci::env_consts env) (env_tables env))
    (em_cval (extend_EnvModel_sortTele fuel env m ci hr hf hc hn)).
Proof.
  intros fuel env m ci hr hf hc hn.
  destruct ci as [cv|cv e hint|cv|cv caps|cv np nf|cv mi rp rs];
    destruct cv as [n ps ty]; destruct ty.
  all: (eapply grows_step; [constructor|exact hf]).
Qed.
Definition checked_growing fuel env (m : EnvModel env) ci val
  (hr : isReservedBasisName (cv_name (toConstantVal ci)) = false)
  (hf : Env_find env (ci_name ci) = None)
  (hc : checkClosedTypeAndVal fuel env (cv_type (toConstantVal ci)) val = true)
  (hv : forall v, const_value ci = Some v -> v = val) :
  GrowingModel m (mkEnv (ci::env_consts env) (env_tables env)).
Proof. exists (extend_EnvModel_checked fuel env m ci val hr hf hc hv); apply checked_growth. Defined.
Definition sort_growing fuel env (m : EnvModel env) ci
  (hr : isReservedBasisName (cv_name (toConstantVal ci)) = false)
  (hf : Env_find env (ci_name ci) = None)
  (hc : checkSortTele fuel env (cv_type (toConstantVal ci)) = true)
  (hn : const_value ci = None) :
  GrowingModel m (mkEnv (ci::env_consts env) (env_tables env)).
Proof. exists (extend_EnvModel_sortTele fuel env m ci hr hf hc hn); apply sort_growth. Defined.
End Generic.
Section Basis.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition nat_growing env (m : EnvModel env)
  (hf : Env_find env natName = None)
  (hz : Env_find (BasisSyntax.natFormerEnv env) natZeroName = None)
  (hs : Env_find (BasisSyntax.natZeroEnv env) natSuccName = None)
  (hr : Env_find (BasisSyntax.natSuccEnv env) natRecName = None) : GrowingModel m (BasisSyntax.natInstalledEnv env).
Proof.
  exists (@NatInstall.recModel V C M H env m hf hz hs hr).
  eapply grows_step; [|exact hr]. eapply grows_step; [|exact hs].
  eapply grows_step; [|exact hz]. eapply grows_step; [constructor|exact hf].
Defined.
Definition eq_growing env (m : EnvModel env)
  (hf : Env_find env eqName = None)
  (hz : Env_find (BasisSyntax.eqFormerEnv env) eqReflName = None)
  (hr : Env_find (BasisSyntax.eqReflEnv env) eqRecName = None) : GrowingModel m (BasisSyntax.eqInstalledEnv env).
Proof.
  exists (@EqInstall.recModel V C M H env m hf hz hr).
  eapply grows_step; [|exact hr]. eapply grows_step; [|exact hz].
  eapply grows_step; [constructor|exact hf].
Defined.
Definition false_growing env (m : EnvModel env)
  (hf : Env_find env falseName = None)
  (hr : Env_find (BasisSyntax.falseFormerEnv env) falseRecName = None) : GrowingModel m (BasisSyntax.falseInstalledEnv env).
Proof.
  exists (@ZeroInstall.falseModel V C M H env m hf hr).
  eapply grows_step; [|exact hr]. eapply grows_step; [constructor|exact hf].
Defined.
Definition empty_growing env (m : EnvModel env)
  (hf : Env_find env emptyName = None)
  (hr : Env_find (BasisSyntax.emptyFormerEnv env) emptyRecName = None) : GrowingModel m (BasisSyntax.emptyInstalledEnv env).
Proof.
  exists (@ZeroInstall.emptyModel V C M H env m hf hr).
  eapply grows_step; [|exact hr]. eapply grows_step; [constructor|exact hf].
Defined.
Definition quot_growing env (m : EnvModel env)
  (he : Env_find env eqName = Some eqCI)
  (hf : Env_find env quotName = None)
  (hm : Env_find (BasisSyntax.quotFormerEnv env) quotMkName = None)
  (hl : Env_find (BasisSyntax.quotMkEnv env) quotLiftName = None)
  (hi : Env_find (BasisSyntax.quotLiftEnv env) quotIndName = None)
  (hs : Env_find (BasisSyntax.quotIndEnv env) quotSoundName = None) : GrowingModel m (BasisSyntax.quotInstalledEnv env).
Proof.
  exists (@QuotInstall.soundModel V C M H env m he hf hm hl hi hs).
  eapply grows_step; [|exact hs]. eapply grows_step; [|exact hi].
  eapply grows_step; [|exact hl]. eapply grows_step; [|exact hm].
  eapply grows_step; [constructor|exact hf].
Defined.
End Basis.
End GrowingModels.
Print Assumptions GrowingModels.quot_growing.
Print Assumptions GrowingModels.sort_growing.
