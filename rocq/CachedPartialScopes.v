(** The basis-backed declaration invariant supplies all syntactic premises
    of cached-knot simulation, including stored recursor rules and tables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceBasisEnvironment SourceOrdinaryShape
  SourceProjectionFrames CachedStoredFrames CachedIotaFrames.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPartialScopes.
Import BlockInstallation BlockPositivity.
Lemma basis_rules:CachedStoredFrames.RulesScope SourceBasisEnvironment.env.
Proof.
  intros c cv mi rp rules hf.
  destruct(@Env_find_In SourceBasisEnvironment.env c(CIRec cv mi rp rules)hf)as[hi _].
  rewrite SourceBasisEnvironment.constants in hi;unfold SourceBasisEnvironment.declarations in hi.
  repeat(destruct hi as[hi|hi];[try discriminate;inversion hi;subst;clear hi|]);try contradiction.
  all: split.
  all: try lia.
  all: intros rule levels pins hin hfire;repeat(destruct hin as[hin|hin];[subst rule;discriminate|]);contradiction.
Qed.
Lemma basis_rhs:CachedIotaFrames.RhsScope SourceBasisEnvironment.env.
Proof.
  intros c cv mi rp rules hf.
  destruct(@Env_find_In SourceBasisEnvironment.env c(CIRec cv mi rp rules)hf)as[hi _].
  rewrite SourceBasisEnvironment.constants in hi;unfold SourceBasisEnvironment.declarations in hi.
  repeat(destruct hi as[hi|hi];[try discriminate;inversion hi;subst;clear hi|]);try contradiction;
    repeat(constructor;[split;reflexivity|]);constructor.
Qed.
Theorem rules:forall env,SourceOrdinaryShape.OnlyBasisData env->CachedStoredFrames.RulesScope env.
Proof. intros env shape c cv mi rp rules hf;exact(basis_rules c cv mi rp rules(shape c _ hf eq_refl)). Qed.
Theorem rhs:forall env,SourceOrdinaryShape.OnlyBasisData env->CachedIotaFrames.RhsScope env.
Proof. intros env shape c cv mi rp rules hf;exact(basis_rhs c cv mi rp rules(shape c _ hf eq_refl)). Qed.
Theorem projections:forall env,env_tables env=[]->SourceProjectionFrames.Scoped env.
Proof.
  intros env ht n i entry hf;unfold Env_findProj,Env_findTable in hf;
    destruct(Env_find env n);[rewrite ht in hf|];discriminate.
Qed.
End CachedPartialScopes.
Print Assumptions CachedPartialScopes.rules.
Print Assumptions CachedPartialScopes.rhs.
Print Assumptions CachedPartialScopes.projections.
