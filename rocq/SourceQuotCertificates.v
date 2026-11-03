(** Actual full iota certificates for Quot.mk establish all three semantic
    constructor domains, including a Prop-valued carrier. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims
  SourceConstants SourceIotaCertificates SourceIotaTeleFit IotaExecution SpineModel TelescopeSubstitution QuotIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotCertificates.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module Q := Quotients.
Definition mkTy u := instantiateLevels [uParamName] [u] (cv_type (toConstantVal B.quotMkRaw)).
Lemma mk_levels : forall u, mkTy u=instL [uParamName] [u] (cv_type (toConstantVal B.quotMkRaw)).
Proof. intro u; unfold mkTy; apply instantiateLevels_defined; reflexivity. Qed.
Lemma mk_closed : forall u d, hasFvar (mkTy u)=false /\ Frame d (mkTy u).
Proof. intros; split; [reflexivity|apply SourceConstants.closed_frame; reflexivity]. Qed.
Section Certificates.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Lemma type_wd : forall u d rho, WellDenoted (em_cval m) env phi rho (readAt d (mkTy u)).
Proof.
  intros u d rho; unfold readAt; rewrite closeN_of_no_fvar by exact (proj1 (mk_closed u d)); rewrite mk_levels.
  rewrite (@WellDenoted_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
  exact (proj1 (@em_mem V ST env m B.quotMkRaw (proj1 (@Env_find_In env quotMkName B.quotMkRaw find_mk)) _ rho)).
Qed.
Theorem constructor_domains : forall ops d gamma rho u A R a,
  (forall e T, opInfer ops env d e=ret T -> SourceClaims.Full env m phi d e T) ->
  (forall x y, opDefEq ops env d x y=ret true -> SourceClaims.DefEq env m phi d x y) ->
  Sat (em_cval m) env phi gamma rho ->
  Forall (SourceIotaCertificates.Good env m phi d gamma rho) [A;R;a] ->
  IotaExecution.iotaCertsFull ops env d (mkTy u) [A;R;a]=ret true ->
  interp (em_cval m) env phi rho (readAt d A) ∈ˢ typeU (Level_eval phi u) /\
  interp (em_cval m) env phi rho (readAt d R) ∈ˢ @Q.relSpace V C M H (interp (em_cval m) env phi rho (readAt d A)) /\
  interp (em_cval m) env phi rho (readAt d a) ∈ˢ interp (em_cval m) env phi rho (readAt d A).
Proof.
  intros ops d gamma rho u A R a hi he hs hargs hr.
  assert (hg : SourceIotaCertificates.Good env m phi d gamma rho (mkTy u)).
  { split; [exact (proj2 (mk_closed u d))|].
    pose proof (SourceContext.ctx_nil_leaves (em_cval m) env phi d gamma (mkTy u)) as hnil.
    assert (hlen : length gamma=d).
    { inversion hargs as [|? ? hA _]; subst; exact (proj1 (proj1 (proj2 hA))). }
    specialize (hnil hlen (SourceConstants.closed_leaves (mkTy u) (proj1 (mk_closed u d)))).
    exact (conj (proj1 hnil) (proj2 hnil rho hs)). }
  destruct (SourceIotaTeleFit.run env m phi d rho gamma ops hi he hs (mkTy u) [A;R;a] hr hg hargs (type_wd u d rho) eq_refl) as [rest hfit].
  unfold readAt in hfit; rewrite closeN_of_no_fvar in hfit by exact (proj1 (mk_closed u d)); rewrite mk_levels in hfit.
  apply (proj1 (TelescopeSubstitution.fit_levels (em_cval m) env (@em_cval_congr V ST env m)
    _ (cv_type (toConstantVal B.quotMkRaw)) [uParamName] [u] phi rho rest)) in hfit.
  exact (@QuotIota.mk_fit_domains V C M H env m (Level_substFn phi [uParamName] [u]) rho
    (interp (em_cval m) env phi rho (readAt d A)) (interp (em_cval m) env phi rho (readAt d R))
    (interp (em_cval m) env phi rho (readAt d a)) rest hfit).
Qed.
End Certificates.
End SourceQuotCertificates.
Print Assumptions SourceQuotCertificates.constructor_domains.
