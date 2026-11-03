(** The full Quot.mk certificates recover grading and the proof-point value
    even when conditional major reduction cannot supply either fact. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  SourceClaims SourceConstants SourceSpines SourceIotaCertificates SourceQuotCertificates
  SourceCertifiedSpine IotaExecution SpineModel QuotIotaSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotCertificateSpine.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module Q := Quotients.
Section Certificates.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis val_mk:forall psi,em_cval m quotMkName psi=@Q.quotMkV V C M H(psi uParamName).
Variable(ops:CheckerOps)(d:nat)(gamma:list Expr)(rho:nat->V).
Hypothesis infer_calls:forall e T,opInfer ops env d e=ret T ->SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls:forall a b,opDefEq ops env d a b=ret true ->SourceClaims.DefEq env m phi d a b.
Theorem graded : forall u A R a,
  Sat(em_cval m)env phi gamma rho ->
  Forall(SourceIotaCertificates.Good env m phi d gamma rho)[A;R;a] ->
  IotaExecution.iotaCertsFull ops env d(SourceQuotCertificates.mkTy u)[A;R;a]=ret true ->
  WellDenoted(em_cval m)env phi rho(readAt d(mkAppN(EConst quotMkName[u])[A;R;a])).
Proof.
  intros u A R a hs hargs hr.
  assert(hg:SourceIotaCertificates.Good env m phi d gamma rho(SourceQuotCertificates.mkTy u)).
  { split;[exact(proj2(SourceQuotCertificates.mk_closed u d))|].
    assert(hlen:length gamma=d).
    { inversion hargs as[|? ? hA _];exact(proj1(proj1(proj2 hA))). }
    pose proof(SourceContext.ctx_nil_leaves(em_cval m)env phi d gamma(SourceQuotCertificates.mkTy u)
      hlen(SourceConstants.closed_leaves _ (proj1(SourceQuotCertificates.mk_closed u d))))as hc.
    exact(conj(proj1 hc)(proj2 hc rho hs)). }
  eapply SourceCertifiedSpine.run with(T:=SourceQuotCertificates.mkTy u)(ops:=ops)(gamma:=gamma);
    [exact infer_calls|exact defeq_calls|exact hs|exact hg|exact hargs| |reflexivity| | |exact hr].
  - exact(@SourceQuotCertificates.type_wd V C M H env m phi find_mk u d rho).
  - change(WellDenoted(em_cval m)env phi rho(EConst quotMkName[u]));exists B.quotMkRaw;auto.
  - unfold readAt;rewrite closeN_of_no_fvar by exact(proj1(SourceQuotCertificates.mk_closed u d)).
    rewrite SourceQuotCertificates.mk_levels.
    exact(proj2(proj2(@em_type_ok V ST env m quotMkName B.quotMkRaw find_mk phi rho[u]eq_refl))).
Qed.
Theorem point : forall u A R a,
  Sat(em_cval m)env phi gamma rho ->
  Forall(SourceIotaCertificates.Good env m phi d gamma rho)[A;R;a] ->
  IotaExecution.iotaCertsFull ops env d(SourceQuotCertificates.mkTy u)[A;R;a]=ret true ->
  Level_eval phi u=0 ->
  interp(em_cval m)env phi rho(readAt d(mkAppN(EConst quotMkName[u])[A;R;a]))=pt.
Proof.
  intros u A R a hs hg hr hz.
  destruct(@SourceQuotCertificates.constructor_domains V C M H env m phi find_mk
    ops d gamma rho u A R a infer_calls defeq_calls hs hg hr)as[hA[hR ha]].
  rewrite SourceSpines.reading,SpineModel.interp_apps.
  change(readAt d(EConst quotMkName[u]))with(EConst quotMkName[u]).
  rewrite(@QuotIotaSound.mk_head V C M H env m find_mk val_mk).
  cbn[map SpineModel.apps].
  transitivity(@Q.quotClass V C M H(Level_eval phi u)
    (interp(em_cval m)env phi rho(readAt d A))(interp(em_cval m)env phi rho(readAt d R))
    (interp(em_cval m)env phi rho(readAt d a))).
  - exact(@Q.quotMkV_app V C M H(Level_eval phi u)
    (interp(em_cval m)env phi rho(readAt d A))(interp(em_cval m)env phi rho(readAt d R))
    (interp(em_cval m)env phi rho(readAt d a))hA hR ha).
  - rewrite hz;reflexivity.
Qed.
End Certificates.
End SourceQuotCertificateSpine.
Print Assumptions SourceQuotCertificateSpine.graded.
Print Assumptions SourceQuotCertificateSpine.point.
