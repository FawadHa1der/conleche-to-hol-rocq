(** Exact structure certificate exclusions when all inductive formers are
    retained reserved basis declarations. Ordinary constants may be present. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReservedStructures.
Import BlockInstallation CoreReduction.
Section Reserved.
Variable env:Env.
Hypothesis reserved:forall c cv caps,Env_find env c=Some(CIInd cv caps) ->Name_mem c reservedBasisNames=true.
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
  rewrite(reserved T cv caps hT);cbn[negb];repeat rewrite andb_false_r;reflexivity.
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
  rewrite(reserved T cv caps hT)in h;cbn[negb]in h;repeat rewrite andb_false_r in h;discriminate.
Qed.
End Reserved.
End SourceReservedStructures.
Print Assumptions SourceReservedStructures.no_eta.
Print Assumptions SourceReservedStructures.no_unit.
