(** Installed source Nat type pins supply the native dispatcher's typing
    premise. No independent function-membership certificate is required. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockPositivity
  CoreLiterals CoreNative LiteralSound SourceClaims SourceNative NatOperationChecks.
Import ListNotations.
Unset Implicit Arguments.
Module NatOperationTyping.
Import CoreLiterals CoreNative NatOperationChecks BlockPositivity.
Lemma binary_not_pred : forall c, Name_mem c binaryNames=true -> Name_eqb c natPredName=false.
Proof.
  intros c hc; destruct (Name_eqb c natPredName) eqn:he; [|reflexivity].
  apply Name_eqb_eq in he; subst c; discriminate.
Qed.
Lemma pinned_type : forall env c ty, Name_mem c binaryNames=true -> natOpTyPinned env c ty=true ->
  ty=EForall (EConst natName []) (EForall (EConst natName []) (SourceNative.binaryCod c)).
Proof.
  intros env c ty hc ht; unfold natOpTyPinned in ht; rewrite (binary_not_pred c hc) in ht.
  destruct ty; try discriminate; destruct ty2; try discriminate.
  apply andb_true_iff in ht as [hd hcod]; apply andb_true_iff in hd as [ha hb].
  apply eqExpr_true in ha,hb; subst ty1 ty2_1.
  unfold natOpCod in hcod; unfold SourceNative.binaryCod.
  destruct (Name_eqb c natBeqName || Name_eqb c natBleName).
  - apply andb_true_iff in hcod as [he _]; apply eqExpr_true in he; subst; reflexivity.
  - apply eqExpr_true in hcod; subst; reflexivity.
Qed.
Theorem signature : forall {V} `{ST : SetTheory V} env (m : EnvModel env) phi c,
  Name_mem c binaryNames=true -> natOpGuard env c=true -> natOpStoredOk env c=true ->
  natLitSupported env=true /\ forall d, SourceClaims.Full env m phi d (EConst c [])
    (EForall (EConst natName []) (EForall (EConst natName []) (SourceNative.binaryCod c))).
Proof.
  intros V ST env m phi c hc hg hp.
  unfold natOpGuard in hg; apply andb_true_iff in hg as [hg hb]; apply andb_true_iff in hg as [hn hdeps].
  split; [exact hn|intro d].
  unfold natOpStoredOk in hp; destruct (Env_find env c) as [ci|] eqn:hfind; [|discriminate].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]; try discriminate.
  apply andb_true_iff in hp as [hl ht]; destruct (cv_lparams cv) eqn:hparams; [|discriminate].
  pose proof (pinned_type env c (cv_type cv) hc ht) as htype.
  apply SourceNative.closed_full; try reflexivity.
  apply LiteralSound.infer_mono; [exists (CIDefn cv value hint); cbn [toConstantVal]; auto|reflexivity].
Qed.
End NatOperationTyping.
Print Assumptions NatOperationTyping.signature.
