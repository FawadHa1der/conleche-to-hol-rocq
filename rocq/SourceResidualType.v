(** Full constructor certificates preserve the actual residual type,
    including its context, grading and IsTy witness. This is the type-side
    companion of SourceCertifiedResidual: a proof-valued constructor still
    has a nonpoint type, so checked index equality can compare that type. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims
  SourceIotaCertificates IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResidualType.
Import BlockInstallation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Residual.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation Good:=(SourceIotaCertificates.Good env model phi d gamma rho).
Theorem fitted:forall T args,
  SourceIotaCertificates.Fit env model phi d rho T args->
  Good T->Forall Good args->WellDenoted cv env phi rho(readAt d T)->
  IsTy(interp cv env phi rho(readAt d T))->
  exists residual,IotaExecution.piResidual T args=Some residual /\Good residual /\
    WellDenoted cv env phi rho(readAt d residual) /\IsTy(interp cv env phi rho(readAt d residual)).
Proof.
  intros T args hf;induction hf as[T|A B a args hwa ha hfit ih];intros hg hargs hw ht.
  - exists T;split;[reflexivity|split;[exact hg|split;assumption]].
  - inversion hargs as[|? ? hga hgas];subst.
    change(WellDenoted cv env phi rho(EForall(readAt d A)(closeN d 1 B)))in hw.
    destruct hw as[hwA[hA[hwB hB]]].
    assert(hr:readAt d(instantiate1 B a 0)=inst0(closeN d 1 B)(readAt d a))
      by(exact(SourceIotaCertificates.residual_reading env model phi d gamma rho A B a hg hga)).
    assert(hwb:WellDenoted cv env phi rho(readAt d(instantiate1 B a 0))).
    { rewrite hr;apply(proj2(@WellDenoted_inst0 V ST cv env phi(closeN d 1 B)(readAt d a)rho hwa));exact(hwB _ ha). }
    assert(htb:IsTy(interp cv env phi rho(readAt d(instantiate1 B a 0)))).
    { rewrite hr,interp_inst0;exact(hB _ ha). }
    destruct(ih(SourceIotaCertificates.good_instantiate env model phi d gamma rho A B a hg hga)hgas hwb htb)
      as[residual[hrun[hgr[hwr htr]]]].
    exists residual;split;[exact hrun|split;[exact hgr|split;assumption]].
Qed.
(** Type equality follows from source defeq without any nonpointness
    premise on constructor values themselves. Both nonpoint facts are
    derived from the types' IsTy witnesses. *)
Theorem compare:forall source target,
  SourceClaims.DefEq env model phi d source target->Sat cv env phi gamma rho->
  Good source->Good target->WellDenoted cv env phi rho(readAt d source)->
  WellDenoted cv env phi rho(readAt d target)->
  IsTy(interp cv env phi rho(readAt d source))->IsTy(interp cv env phi rho(readAt d target))->
  interp cv env phi rho(readAt d source)=interp cv env phi rho(readAt d target).
Proof.
  intros source target he hs[hfs[hcs hgs]][hft[hct hgt]]hws hwt hts htt.
  exact(he gamma rho hfs hft hcs hct hs hgs hgt hws hwt(IsTy_ne_pt hts)(IsTy_ne_pt htt)).
Qed.
End Residual.
End SourceResidualType.
Print Assumptions SourceResidualType.fitted.
Print Assumptions SourceResidualType.compare.
