(** Typing the actual accepted rule in the environment where its inference
    call ran, then transporting that proved reading to the final model.
    The semantic inference service is explicit and is not a prepackaged
    RHS correctness conclusion. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  BlockRecursorFacts MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  SourceClaims SourceConstants SignatureReading.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedRuleTyping.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Checked.
Context{V:Type}{ST:SetTheory V}.
Variables(envR env3:Env)(modelR:EnvModel envR)(ops:CheckerOps)(phi:Name->nat).
Hypothesis related:SignatureReading.Related envR env3.
Hypothesis infer:forall e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR modelR phi 0 e ty.
Theorem reading:forall envT cv n rhs,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval modelR)env3 phi rho rhs.
Proof.
  intros envT cv n rhs[hb[hf[hl[hr[[ty hi]hrest]]]]]rho.
  assert(hbound:bvarBound rhs=0)by(apply bounded_spec in hb;lia).
  pose proof(SourceConstants.closed_frame 0 rhs hf hbound)as hframe.
  destruct(ctx_nil_leaves(em_cval modelR)envR phi 0[]rhs eq_refl(SourceConstants.closed_leaves rhs hf))as[hc hg].
  destruct(infer rhs ty hi hframe)as[_[_ hs]].
  destruct(hs[]rho hc I(hg rho I))as[hw _].
  unfold readAt in hw;rewrite closeN_of_no_fvar in hw by exact hf.
  exact(SignatureReading.well_denoted _ _ _ related _ _ _ hw).
Qed.
Theorem frozen:forall envT cv n rhs base,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval modelR)env3 phi rho rhs /\
  interp(em_cval modelR)env3 phi rho rhs=interp(em_cval modelR)env3 phi base rhs.
Proof. intros envT cv n rhs base hr rho;split;[exact(reading envT cv n rhs hr rho)|apply interp_closed;exact(proj1 hr)]. Qed.
End Checked.
End CheckedRuleTyping.
Print Assumptions CheckedRuleTyping.frozen.
