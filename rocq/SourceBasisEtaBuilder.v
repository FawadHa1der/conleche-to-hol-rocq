(** The literal basis families are eta-silent. Basis installation therefore
    preserves previously constructed eta builders by actual lookup growth. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BasisSyntax BlockInstall
  SourceBasisStage SourceBasisPreservation SourceModelExtension SourceEtaBuilder.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisEtaBuilder.
Import BlockInstallation.
Lemma silent:forall kind former caps,
  In(CIInd former caps)(SourceBasisStage.declarations kind)->caps_eta caps=false.
Proof.
  intros kind former caps inside;destruct kind;
    cbn[SourceBasisStage.declarations BasisSyntax.natBasis]in inside;
    repeat destruct inside as[inside|inside];try contradiction;
    inversion inside;reflexivity.
Qed.
Lemma back:forall env kind next,SourceBasisStage.check env kind=ret next->
  forall T former caps,Env_find next T=Some(CIInd former caps)->caps_eta caps=true->
    Env_find env T=Some(CIInd former caps).
Proof.
  intros env kind next run T former caps found eta.
  destruct(SourceBasisStage.run env kind next run)as[pre[unique ->]].
  destruct(SourceBasisPreservation.installed_inv _ _ _ _ found)as[inside|old];[|exact old].
  rewrite(silent kind former caps inside)in eta;discriminate.
Qed.
Section Preservation.
Context{V:Type}{ST:SetTheory V}.
Theorem checked:forall env cval kind next nextval,
  SourceBasisStage.check env kind=ret next->SourceModelExtension.Holds env cval next nextval->
  SourceEtaBuilder.Holds env cval->SourceEtaBuilder.Holds next nextval.
Proof. intros env cval kind next nextval run growth old;exact(SourceEtaBuilder.transfer _ _ _ _ growth(back env kind next run)old). Qed.
End Preservation.
End SourceBasisEtaBuilder.
Print Assumptions SourceBasisEtaBuilder.checked.
