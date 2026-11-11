(** Frozen-name extension preserves canonical field domains individually,
    not merely the existence of complete fitted payloads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall OpenTyping
  ResolvedReading SourceModelExtension NestedFrozenFields TelescopeDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrozenDomains.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(frozen:Env)(values:Name->(Name->nat)->V)(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds frozen values env cval.
Theorem supported:forall fs,Forall(fun f=>BlockInstallation.constsResolve frozen f=true)fs->forall phi rho,
  TelescopeDomainReading.Equal(interp cval env phi)(interp values frozen phi)rho rho fs fs.
Proof.
  intros fs support;induction support as[|f fs support rest IH];intros phi rho;[exact I|split].
  - exact(ResolvedReading.interp_resolved values cval frozen env
      (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)f support phi rho).
  - intros x member;apply IH.
Qed.
Theorem canonical:forall a d fs tail,BlockInstallation.constsResolve frozen a=true->
  OpenTyping.readAt d a=InductiveBlocks.mkPis fs tail->forall phi rho,
  TelescopeDomainReading.Equal(interp cval env phi)(interp values frozen phi)rho rho fs fs.
Proof.
  intros a d fs tail support reading;apply supported;apply(NestedFrozenFields.telescope_support fs tail frozen).
  rewrite <-reading;apply NestedFrozenFields.close_support;exact support.
Qed.
End Reading.
End NestedFrozenDomains.
Print Assumptions NestedFrozenDomains.canonical.
