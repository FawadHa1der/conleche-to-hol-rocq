(** Runtime certificates can be read in the frozen declaration model.
    This uses semantic lookup/value/table extension, not operational
    monotonicity of checker callbacks. The executed universe instance is
    then converted to the original declaration at its substituted valuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenSyntaxFacts SpineModel TelescopeSubstitution SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenTelescopeFit.
Import BlockInstallation.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Theorem fit:forall xs phi rho T rest,WellDenoted cval env phi rho T->
  (SpineModel.TeleFit cval env phi rho T xs rest<->SpineModel.TeleFit nextval next phi rho T xs rest).
Proof.
  induction xs as[|a xs ih];intros phi rho T rest hw.
  - pose proof(proj1(SourceModelExtension.denotation env cval next nextval extension T phi rho hw))as he.
    split;intro hf;apply SpineModel.fit_nil_inv in hf;subst rest.
    + rewrite <-he;constructor.
    + rewrite he;constructor.
  - split;intro hf;inversion hf as[|rho' A B a' xs' rest' ha hb];subst.
    + cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
      pose proof(proj1(SourceModelExtension.denotation env cval next nextval extension A phi rho hwA))as he.
      constructor;[rewrite he;exact ha|apply(proj1(ih phi(push a rho)B rest(hwB a ha)));exact hb].
    + cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
      pose proof(proj1(SourceModelExtension.denotation env cval next nextval extension A phi rho hwA))as he.
      rewrite he in ha;constructor;[exact ha|apply(proj2(ih phi(push a rho)B rest(hwB a ha)));exact hb].
Qed.
Hypothesis congruent:forall n phi psi,(forall p,phi p=psi p)->nextval n phi=nextval n psi.
Theorem instance:forall xs T ks us phi rho rest,
  allLevelParamsDefined ks T=true->length us=length ks->
  WellDenoted cval env(Level_substFn phi ks us)rho T->
  (SpineModel.TeleFit nextval next phi rho(instantiateLevels ks us T)xs rest<->
    SpineModel.TeleFit cval env(Level_substFn phi ks us)rho T xs rest).
Proof.
  intros xs T ks us phi rho rest hd hl hw.
  rewrite OpenSyntaxFacts.instantiateLevels_defined by(assumption||symmetry;assumption).
  rewrite(TelescopeSubstitution.fit_levels nextval next congruent xs T ks us phi rho rest).
  symmetry;apply fit;exact hw.
Qed.
End Extension.
End FrozenTelescopeFit.
Print Assumptions FrozenTelescopeFit.instance.
