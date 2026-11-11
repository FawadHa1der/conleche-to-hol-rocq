(** Every retained normal constructor field is a well-denoted type at
    its actual satisfied source context, throughout its dependent spine. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FieldWalkFacts FlatTeleAcc SourceClaims SourceFramedReading SourceFlatReading
  SourceTelescopeReading SourceRawTelescope ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNormalFieldTyping.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma domain:forall rho d A B,SourceFramedReading.At env model phi rho d(EForall A B)->
  SourceFramedReading.At env model phi rho d A.
Proof. intros rho d A B[g[ht hs]];exists g;split;[exact(ParameterContextBridge.domain cv env phi g d A B ht)|exact hs]. Qed.
Theorem good:forall ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->forall rho,
  SourceFramedReading.At env model phi rho dep e->
  SourceRawTelescope.Good cv env phi(FlatTelescopeAccessibility.readFields dep nds)rho.
Proof.
  intros ctx prog n dep e kinds ads nds rest run;induction run as[dep e|n dep a b kind nf kinds ads nds rest flat run ih];intros rho reading;[exact I|].
  destruct(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf flat rho
    (domain rho dep a b reading))as[[denoted typed]equal].
  split;[exact denoted|split;[exact typed|]].
  intros x hx;apply ih.
  apply(SourceFramedReading.at_open env model phi rho dep a b x reading).
  change(x ∈ˢ interp cv env phi rho(readAt dep nf))in hx;rewrite <-equal in hx;exact hx.
Qed.
End Fields.
End SourceNormalFieldTyping.
Print Assumptions SourceNormalFieldTyping.good.
