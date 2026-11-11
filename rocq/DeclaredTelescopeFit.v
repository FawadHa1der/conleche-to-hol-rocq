(** A fitted raw constructor telescope depends only on its declared
    universe names. This transports the full certificate fit, preserving
    proof-valued arguments and the exact residual type value. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel SourceLevelSupport.
Unset Implicit Arguments.
Module DeclaredTelescopeFit.
Section Fits.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi psi:Name->nat)(ks:list Name).
Local Abbreviation cval:=(em_cval model).
Hypothesis agree:forall n,In n ks->phi n=psi n.
Theorem valuation:forall xs T rho rest,allLevelParamsDefined ks T=true->
  (SpineModel.TeleFit cval env phi rho T xs rest<->SpineModel.TeleFit cval env psi rho T xs rest).
Proof.
  induction xs as[|x xs ih];intros T rho rest hd.
  - split;intro hf;apply SpineModel.fit_nil_inv in hf;subst rest.
    + rewrite(SourceLevelSupport.reading env model ks T phi psi rho hd agree);constructor.
    + rewrite <-(SourceLevelSupport.reading env model ks T phi psi rho hd agree);constructor.
  - split;intro hf;inversion hf;subst;cbn[allLevelParamsDefined]in hd;apply andb_true_iff in hd as[hA hB];constructor.
    + rewrite <-(SourceLevelSupport.reading env model ks A phi psi rho hA agree);assumption.
    + apply(proj1(ih B(push x rho)rest hB));assumption.
    + rewrite(SourceLevelSupport.reading env model ks A phi psi rho hA agree);assumption.
    + apply(proj2(ih B(push x rho)rest hB));assumption.
Qed.
End Fits.
End DeclaredTelescopeFit.
Print Assumptions DeclaredTelescopeFit.valuation.
