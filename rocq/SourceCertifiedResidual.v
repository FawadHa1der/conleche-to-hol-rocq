(** The executed constructor certificate telescope ends at its exact
    piResidual expression. This gives the semantic result type used by the
    source index comparison, without requiring a nonpoint constructor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants
  SourceSpines SourceIotaCertificates SourceIotaTeleFit IotaExecution SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCertifiedResidual.
Import BlockInstallation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Residual.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation Good:=(SourceIotaCertificates.Good env model phi d gamma rho).
Theorem fitted:forall T args,
  SourceIotaCertificates.Fit env model phi d rho T args->
  Good T->Forall Good args->WellDenoted cv env phi rho(readAt d T)->
  forall head residual,
  WellDenoted cv env phi rho head->interp cv env phi rho head ∈ˢ interp cv env phi rho(readAt d T)->
  IotaExecution.piResidual T args=Some residual->
  WellDenoted cv env phi rho(mkAppN head(map(readAt d)args)) /\
  interp cv env phi rho(mkAppN head(map(readAt d)args)) ∈ˢ interp cv env phi rho(readAt d residual).
Proof.
  intros T args hfit;induction hfit as[T|A B a args hwa ha hfit ih];
    intros hgood hargs hwT head residual hhead hmem hr.
  - cbn[IotaExecution.piResidual]in hr;inversion hr;subst residual;exact(conj hhead hmem).
  - inversion hargs as[|? ? hga hgas];subst.
    change(WellDenoted cv env phi rho(EForall(readAt d A)(closeN d 1 B)))in hwT.
    destruct hwT as[hwA[hA[hwB hB]]].
    assert(hread:readAt d(instantiate1 B a 0)=inst0(closeN d 1 B)(readAt d a)).
    { exact(SourceIotaCertificates.residual_reading env model phi d gamma rho A B a hgood hga). }
    change(interp cv env phi rho head ∈ˢ piV(interp cv env phi rho(readAt d A))
      (fun x=>interp cv env phi(push x rho)(closeN d 1 B)))in hmem.
    cbn[map mkAppN];apply(ih
      (SourceIotaCertificates.good_instantiate env model phi d gamma rho A B a hgood hga)hgas).
    + rewrite hread;apply(proj2(@WellDenoted_inst0 V ST cv env phi(closeN d 1 B)(readAt d a)rho hwa));exact(hwB _ ha).
    + exact(@SpineModel.wellDenoted_app_typed V ST cv env phi rho head(readAt d a)
        (interp cv env phi rho(readAt d A))(fun x=>interp cv env phi(push x rho)(closeN d 1 B))hhead hwa hmem ha hA).
    + rewrite hread,interp_inst0;exact(app_mem_piV hmem ha).
    + exact hr.
Qed.
End Residual.
End SourceCertifiedResidual.
Print Assumptions SourceCertifiedResidual.fitted.
