(** Exact projection/structure branches are unavailable in a basis-only
    environment. These are executable exclusions, not semantic assumptions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreInference CoreReduction CoreCertificates MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisRestrictions.
Import BlockInstallation CoreReduction.
Section Tables.
Variable env:Env.
Hypothesis tables:env_tables env=[].
Lemma projection_missing : forall T i,Env_findProj env T i=None.
Proof. intros;unfold Env_findProj,Env_findTable;rewrite tables;destruct(Env_find env T);reflexivity. Qed.
Theorem no_projection_inference : forall sn i e te T,CoreInference.inferProjection env sn i e te=ret T ->False.
Proof. intros;unfold CoreInference.inferProjection in H;destruct(getAppFn te);try discriminate;rewrite projection_missing in H;discriminate. Qed.
Theorem no_projection_reduction : forall mode r d sn i e e',reduceProjCore mode r env d sn i e=ret(Some e') ->False.
Proof.
  intros mode r d sn i e e' h;unfold reduceProjCore in h;apply bind_ok in h as[c[hc h]].
  rewrite projection_missing in h;discriminate.
Qed.
End Tables.
Section Reserved.
Variable env:Env.
Hypothesis reserved:forall c ci,Env_find env c=Some ci ->Name_mem c reservedBasisNames=true.
Lemma no_eta_with : forall r d a b wtb,CoreCertificates.structEtaCertWith r env d a b wtb=ret false.
Proof.
  intros r d a b wtb;unfold CoreCertificates.structEtaCertWith.
  destruct(getAppFn a)as[j|j ty|u|cn us|f x|A x|A x|A x y|lit|sn idx sub];try reflexivity.
  destruct(Env_find env cn)as[ci|]eqn:hfind;[|reflexivity].
  destruct ci as[cv|cv value hint|cv|cv caps|cvc np nf|cv mi rp rules];try reflexivity.
  destruct(length(getAppArgs a)=?np+nf);[|reflexivity].
  destruct(getAppFn wtb)as[j|j ty|u|T ust|f x|A x|A x|A x y|lit|sn idx sub];try reflexivity.
  destruct(Env_find env T)as[ci|]eqn:hT;[|reflexivity].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np' nf'|cv mi rp rules];try reflexivity.
  rewrite(reserved T(CIInd cv caps)hT);cbn[negb];repeat rewrite andb_false_r;reflexivity.
Qed.
Theorem no_eta : forall r d a b,CoreCertificates.structEtaCert r env d a b=ret true ->False.
Proof.
  intros r d a b h;unfold CoreCertificates.structEtaCert in h.
  destruct(CoreCertificates.etaCtorShape env a);[|discriminate].
  apply bind_ok in h as[t[ht h]];apply bind_ok in h as[wt[hwt h]];rewrite no_eta_with in h;discriminate.
Qed.
Theorem no_unit : forall r d a b,CoreCertificates.structUnitCert r env d a b=ret true ->False.
Proof.
  intros r d a b h;unfold CoreCertificates.structUnitCert in h.
  apply bind_ok in h as[t[ht h]];apply bind_ok in h as[wt[hwt h]].
  destruct(getAppFn wt)as[j|j ty|u|T us|f x|A x|A x|A x y|lit|sn idx sub];try discriminate.
  destruct(Env_find env T)as[ci|]eqn:hT;[|discriminate].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mi rp rules];try discriminate.
  rewrite(reserved T(CIInd cv caps)hT)in h;cbn[negb]in h;repeat rewrite andb_false_r in h;discriminate.
Qed.
End Reserved.
End SourceBasisRestrictions.
Print Assumptions SourceBasisRestrictions.no_eta.
Print Assumptions SourceBasisRestrictions.no_unit.
