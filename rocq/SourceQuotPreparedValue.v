(** Preparing a quotient major preserves its value also in the Prop case.
    The additional grading there comes from the actual firing certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax LevelCompare BlockInstall OpenTyping SourceFrame SourceContext SourceClaims
  SourceSpines SourceIotaCertificates SourceQuotCertificateSpine SourceQuotCertificates
  IotaExecution IotaRunFacts QuotIotaExecution QuotIotaSound SourceQuotExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotPreparedValue.
Import BlockInstallation OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module Q := Quotients.
Module E := QuotIotaExecution.
Section Values.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_quot:Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis val_mk:forall psi,em_cval m quotMkName psi=@Q.quotMkV V C M H(psi uParamName).
Variable(ops:CheckerOps)(d:nat)(gamma:list Expr)(rho:nat->V).
Hypothesis infer_calls:forall e T,opInfer ops env d e=ret T ->SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls:forall a b,opDefEq ops env d a b=ret true ->SourceClaims.DefEq env m phi d a b.
Theorem agreement : forall mode u v us A R D f h major A' R' a,
  verifiedChecks mode=true ->Sat(em_cval m)env phi gamma rho ->
  SourceIotaCertificates.Good env m phi d gamma rho major ->
  SourceIotaCertificates.Good env m phi d gamma rho(mkAppN(EConst quotMkName us)[A';R';a]) ->
  WellDenoted(em_cval m)env phi rho(readAt d major) ->
  interp(em_cval m)env phi rho(readAt d major) ∈ˢ
    @Q.quotSet V C M H(Level_eval phi u)
      (interp(em_cval m)env phi rho(readAt d A))(interp(em_cval m)env phi rho(readAt d R)) ->
  SourceClaims.Red env m phi d major(mkAppN(EConst quotMkName us)[A';R';a]) ->
  IotaExecution.fireCheck mode ops env d(toConstantVal B.quotLiftStored)5 5 E.liftRule
    (toConstantVal B.quotMkRaw)[u;v]us[A;R;D;f;h;major][A';R';a]=ret true ->
  WellDenoted(em_cval m)env phi rho(readAt d(mkAppN(EConst quotMkName us)[A';R';a])) /\
  interp(em_cval m)env phi rho(readAt d major)=
    interp(em_cval m)env phi rho(readAt d(mkAppN(EConst quotMkName us)[A';R';a])).
Proof.
  intros mode u v us A R D f h major A' R' a hv hs hg hg' hw hq hr hfire.
  destruct(classic_em(interp(em_cval m)env phi rho(readAt d major)=pt))as[hp|hn].
  - assert(hu:Level_eval phi u=0).
    { destruct(Level_eval phi u)as[|n]eqn:hu;[reflexivity|].
      exfalso;exact(@QuotIotaSound.positive_quotient_no_point V C M H n _ _ _ hq hp). }
    assert(h3:IotaExecution.iotaCase3 env E.liftRule(toConstantVal B.quotMkRaw)[u]=true).
    { destruct(IotaExecution.iotaCase3 env E.liftRule(toConstantVal B.quotMkRaw)[u])eqn:he;[reflexivity|].
      exfalso;exact(SourceQuotExecution.case3_false env find_quot u phi he hu). }
    destruct(IotaRunFacts.fireCheck_success mode ops env d(toConstantVal B.quotLiftStored)5 5 E.liftRule
      (toConstantVal B.quotMkRaw)[u;v]us[A;R;D;f;h;major][A';R';a]hfire hv h3)
      as[hl[_[hc _]]].
    change(UniverseCompare.isEquivList us[u]=Some true)in hl.
    pose proof(UniverseCompare.isEquivList_sound us[u]hl phi)as he.
    destruct us as[|u' us];[discriminate|];destruct us;[|discriminate].
    inversion he as[hlevel];assert(hu':Level_eval phi u'=0)by congruence.
    change(IotaExecution.iotaCertsFull ops env d(SourceQuotCertificates.mkTy u')[A';R';a]=ret true)in hc.
    apply SourceSpines.good in hg' as[_ hargs].
    split.
    + exact(@SourceQuotCertificateSpine.graded V C M H env m phi find_mk ops d gamma rho
        infer_calls defeq_calls u' A' R' a hs hargs hc).
    + rewrite hp;symmetry;exact(@SourceQuotCertificateSpine.point V C M H env m phi find_mk val_mk
        ops d gamma rho infer_calls defeq_calls u' A' R' a hs hargs hc hu').
  - destruct(hr(proj1 hg))as[_[_ hsem]].
    exact(hsem gamma rho(proj1(proj2 hg))hs(proj2(proj2 hg))hw hn).
Qed.
End Values.
End SourceQuotPreparedValue.
Print Assumptions SourceQuotPreparedValue.agreement.
