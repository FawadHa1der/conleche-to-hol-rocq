(** Successful full telescope certificates grade the actual application
    spine, including arguments whose values are the proof point. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping
  SourceFrame SourceContext SourceClaims SourceSpines SourceIotaCertificates SourceIotaTeleFit
  IotaExecution SpineModel.
Unset Implicit Arguments.
Module SourceCertifiedSpine.
Import BlockInstallation OpenTyping SourceFrame SourceContext.
Section Spines.
Context {V : Type} `{ST : SetTheory V}.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat)(d:nat)(gamma:list Expr)(rho:nat->V)(ops:CheckerOps).
Hypothesis infer_calls:forall e T,opInfer ops env d e=ret T ->SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls:forall a b,opDefEq ops env d a b=ret true ->SourceClaims.DefEq env m phi d a b.
Theorem run : forall T args f,
  Sat(em_cval m)env phi gamma rho ->
  SourceIotaCertificates.Good env m phi d gamma rho T ->
  Forall(SourceIotaCertificates.Good env m phi d gamma rho)args ->
  WellDenoted(em_cval m)env phi rho(readAt d T) ->
  SpineModel.teleArity(length args)T=true ->
  WellDenoted(em_cval m)env phi rho(readAt d f) ->
  interp(em_cval m)env phi rho(readAt d f) ∈ˢ interp(em_cval m)env phi rho(readAt d T) ->
  IotaExecution.iotaCertsFull ops env d T args=ret true ->
  WellDenoted(em_cval m)env phi rho(readAt d(mkAppN f args)).
Proof.
  intros T args f hs hg hargs hwT ha hwf hf hr.
  pose proof(SourceIotaCertificates.run env m phi d gamma rho ops infer_calls defeq_calls hs
    T args hr hg hargs hwT)as hfit.
  pose proof(SourceIotaCertificates.arguments env m phi d rho T args hfit)as hwa.
  assert(hframes:Forall(Frame d)args).
  { eapply Forall_impl;[|exact hargs];intros a h;exact(proj1 h). }
  destruct(SourceIotaTeleFit.original env m phi d rho T args hfit(proj1 hg)hframes ha)as[rest ht].
  rewrite SourceSpines.reading.
  assert(ht':SpineModel.TeleFit(em_cval m)env phi rho(readAt d T)
    (map(interp(em_cval m)env phi rho)(map(readAt d)args))rest).
  { rewrite map_map;exact ht. }
  assert(hwa':Forall(WellDenoted(em_cval m)env phi rho)(map(readAt d)args)).
  { apply Forall_map;exact hwa. }
  exact(proj1(@SpineModel.wellDenoted_of_fit V ST(em_cval m)env phi
    (map(readAt d)args)(readAt d f)rho rho(readAt d T)rest ht' hwT hwf hf hwa')).
Qed.
End Spines.
End SourceCertifiedSpine.
Print Assumptions SourceCertifiedSpine.run.
