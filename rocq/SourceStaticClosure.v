(** Full source declaration installation preserves the syntactic backing
    of the memoized checker, including arbitrary accepted inductive blocks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics EnvExtend BasisSyntax BlockInstall SourceScopes SourceDeclaration SourceValues
  SourceBasisStage SourceBasisFacts SourceBasisPreservation SourceBasisEnvironment SourceOrdinaryShape
  SourceCheckDecl SourceInductiveStage SourceTrustStage NatDefinitionStage
  CachedBlockStatic CachedPartialScopes CachedAxiomStage CachedImmediateGeometry BlockProjectionScopes BlockStaticClosure.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStaticClosure.
Import BlockInstallation.
Module S:=CachedBlockStatic.
Lemma empty:S.Holds Env_empty.
Proof. constructor;try(intros;discriminate);apply BlockProjectionScopes.empty. Qed.
Theorem ordinary:forall env ci,S.Holds env->SourceOrdinaryShape.dataInfo ci=false->SourceScopes.ConstantScoped ci->
  S.Holds(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci hs hd hc;constructor.
  - apply SourceScopes.cons;[exact(S.scopes env hs)|exact hc].
  - intros n cv mi rp rules hf;destruct(Env_find_prepend_inv env ci(CIRec cv mi rp rules)n hf)as[[he hn]|[hne ho]].
    + subst ci;discriminate.
    + exact(S.rules env hs n cv mi rp rules ho).
  - intros n cv mi rp rules hf;destruct(Env_find_prepend_inv env ci(CIRec cv mi rp rules)n hf)as[[he hn]|[hne ho]].
    + subst ci;discriminate.
    + exact(S.rhs env hs n cv mi rp rules ho).
  - exact(S.tables env hs).
Qed.
Theorem basis:forall env kind out,S.Holds env->SourceBasisStage.check env kind=ret out->S.Holds out.
Proof.
  intros env kind out hs hr;destruct(SourceBasisStage.run _ _ _ hr)as[hp[hfresh ->]];constructor.
  - apply SourceBasisPreservation.scoped;exact(S.scopes env hs).
  - intros n cv mi rp rules hf;destruct(SourceBasisPreservation.installed_inv _ env n(CIRec cv mi rp rules)hf)as[hi|ho].
    + destruct(@Env_find_In _ n(CIRec cv mi rp rules)hf)as[_ <-].
      exact(CachedPartialScopes.basis_rules _ cv mi rp rules(SourceBasisFacts.declarations_basis kind _ hi)).
    + exact(S.rules env hs n cv mi rp rules ho).
  - intros n cv mi rp rules hf;destruct(SourceBasisPreservation.installed_inv _ env n(CIRec cv mi rp rules)hf)as[hi|ho].
    + destruct(@Env_find_In _ n(CIRec cv mi rp rules)hf)as[_ <-].
      exact(CachedPartialScopes.basis_rhs _ cv mi rp rules(SourceBasisFacts.declarations_basis kind _ hi)).
    + exact(S.rhs env hs n cv mi rp rules ho).
  - apply(BlockProjectionScopes.same_tables env);[apply SourceBasisPreservation.installed_tables|exact(S.tables env hs)].
Qed.
Theorem axiom:forall ops env cv out,S.Holds env->SourceCheckDecl.axiom ops env cv=ret out->S.Holds out.
Proof.
  intros ops env cv out hs hr;rewrite CachedAxiomStage.source_split in hr;destruct(Name_eqb(cv_name cv)quotSoundName).
  - unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.SourceCanon.infoEqFast _ _);[inversion hr;subst;exact hs|discriminate].
  - apply bind_ok in hr as[[][hc hr]];destruct(CachedImmediateGeometry.axiom_tail _ _ _ hr)as[he|he];subst out;[exact hs|].
    apply ordinary;[exact hs|reflexivity|split;[exact(SourceDeclaration.checked_scope _ _ _ hc)|intros v hv;discriminate]].
Qed.
Theorem declaration:forall mode ops pins env d out,S.Holds env->SourceCheckDecl.check mode ops pins env d=ret out->S.Holds out.
Proof.
  intros mode ops pins env d out hs hr;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv];cbn[SourceCheckDecl.check]in hr.
  - eapply axiom;eassumption.
  - destruct(NatDefinitionStage.run _ _ _ _ _ _ _ hr)as[ht[hv[-> hrest]]].
    apply ordinary;[exact hs|reflexivity|].
    eapply SourceScopes.checked;[reflexivity|intros v he;inversion he;reflexivity|exact ht|exact hv].
  - apply bind_ok in hr as[[][hc hv]].
    destruct(SourceValues.theorem_run _ _ _ _ _ hv)as[hval[-> hprop]].
    apply ordinary;[exact hs|reflexivity|split;[exact(SourceDeclaration.checked_scope _ _ _ hc)|intros v he;discriminate]].
  - destruct(SourceTrustStage.opaque_run _ _ _ _ _ hr)as[hc[hv hp]].
    destruct(SourceValues.opaque_run _ _ _ _ _ hv)as[hval ->].
    apply ordinary;[exact hs|reflexivity|split;[exact(SourceDeclaration.checked_scope _ _ _ hc)|intros v he;discriminate]].
  - eapply basis;eassumption.
  - destruct(SourceInductiveStage.inductive_run _ _ _ _ _ hr)as[[kind[hk hb]]|[hk[hp[parts[hparts hb]]]]].
    + eapply basis;eassumption.
    + eapply BlockStaticClosure.block;eassumption.
  - destruct(SourceInductiveStage.quotient_run _ _ _ _ hr)as[hp[[hk hb]|[hk ->]]];[eapply basis;eassumption|exact hs].
Qed.
Theorem fold:forall ds mode ops pins env out,S.Holds env->SourceCheckDecl.fold mode ops pins env ds=ret out->S.Holds out.
Proof.
  induction ds;intros mode ops pins env out hs hr;[inversion hr;subst;exact hs|].
  cbn[SourceCheckDecl.fold]in hr;apply bind_ok in hr as[next[hd hr]];eapply IHds;[eapply declaration;[exact hs|exact hd]|exact hr].
Qed.
End SourceStaticClosure.
Print Assumptions SourceStaticClosure.fold.
