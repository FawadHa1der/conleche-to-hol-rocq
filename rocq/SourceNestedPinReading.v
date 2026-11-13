(** Auxiliary rule pins execute the exact closed prefix substitution.
    Their values are read in the runtime prefix frame and recursor universe. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping StoredNestedPins IotaExecution CachedTelescopeSyntax ListInstantiation BulkFold
  SourceBulkReading HoleMono SourceFrame CachedStoredFrames UniverseRuleReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPinReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping.
Lemma abstraction:forall k e d,fvarRange e<=k->abstractPrefix k d e=closeN k d e.
Proof.
  induction k;intros e d bound;cbn[abstractPrefix].
  - symmetry;apply closeN_of_no_fvar,StoredNestedPins.range_free;lia.
  - rewrite IHk by(exact(StoredNestedPins.abstract_top e k d bound)).
    apply closeN_abstract1;exact bound.
Qed.
Lemma close_free:forall e d k,hasFvar(closeN d k e)=false.
Proof. induction e;intros;cbn[closeN hasFvar];try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity. Qed.
Lemma close_declared:forall e ks d k,allLevelParamsDefined ks e=true->allLevelParamsDefined ks(closeN d k e)=true.
Proof.
  induction e;intros ks d k declared;cbn[allLevelParamsDefined closeN]in *;try exact declared;try reflexivity;
    repeat rewrite andb_true_iff in *;intuition eauto.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env).
Lemma prefix_append:forall (xs ys:list V)rho,
  SourceBulkReading.prefix(xs++ys)rho=SourceBulkReading.prefix xs(SourceBulkReading.prefix ys rho).
Proof. induction xs;intros.
  - reflexivity.
  - change(push a(SourceBulkReading.prefix(xs++ys)rho)=push a(SourceBulkReading.prefix xs(SourceBulkReading.prefix ys rho))).
    rewrite IHxs;reflexivity. Qed.
Lemma prefix_reverse:forall(xs:list V)rho,SourceBulkReading.prefix(rev xs)rho=HoleMonotonicity.consList xs rho.
Proof.
  induction xs;intros;cbn[rev HoleMonotonicity.consList];[reflexivity|].
  rewrite prefix_append;cbn[SourceBulkReading.prefix];apply IHxs.
Qed.
Theorem reading:forall theta ks us dep rho args e,
  length us=length ks->fvarRange e<=length args->allLevelParamsDefined ks e=true->
  Forall(fun a=>bvarBound a=0)args->
  interp(em_cval model)env theta rho(readAt dep
    (IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))))=
  interp(em_cval model)env(Level_substFn theta ks us)
    (HoleMonotonicity.consList(map(fun a=>interp(em_cval model)env theta rho(readAt dep a))args)rho)
    (readAt(length args)e).
Proof.
  intros theta ks us dep rho args e arity range declared bounded.
  rewrite(abstraction _ _ _ range).
  replace(length args-1)with(0+length args-1)by lia.
  rewrite CachedTelescopeSyntax.spine_chain,<-BulkFold.chain_correct.
  rewrite SourceBulkReading.reading_zero.
  - rewrite map_rev,prefix_reverse.
    exact(proj1(UniverseRuleReading.instantiated env model ks us(closeN(length args)0 e)
      (close_declared e ks _ _ declared)arity theta _)).
  - rewrite CachedStoredFrames.levels_fvar;apply close_free.
  - apply Forall_rev;exact bounded.
Qed.
Theorem denotation:forall theta ks us dep rho args e,
  length us=length ks->fvarRange e<=length args->allLevelParamsDefined ks e=true->
  Forall(fun a=>bvarBound a=0)args->
  Forall(fun a=>WellDenoted(em_cval model)env theta rho(readAt dep a))args->
  (WellDenoted(em_cval model)env theta rho(readAt dep
    (IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))))<->
  WellDenoted(em_cval model)env(Level_substFn theta ks us)
    (HoleMonotonicity.consList(map(fun a=>interp(em_cval model)env theta rho(readAt dep a))args)rho)
    (readAt(length args)e)).
Proof.
  intros theta ks us dep rho args e arity range declared bounded ready.
  rewrite(abstraction _ _ _ range).
  replace(length args-1)with(0+length args-1)by lia.
  rewrite CachedTelescopeSyntax.spine_chain,<-BulkFold.chain_correct.
  rewrite SourceBulkReading.denotation_zero.
  - rewrite map_rev,prefix_reverse.
    exact(proj2(UniverseRuleReading.instantiated env model ks us(closeN(length args)0 e)
      (close_declared e ks _ _ declared)arity theta _)).
  - rewrite CachedStoredFrames.levels_fvar;apply close_free.
  - apply Forall_rev;exact bounded.
  - apply Forall_rev;exact ready.
Qed.
End Reading.
End SourceNestedPinReading.
Print Assumptions SourceNestedPinReading.reading.
Print Assumptions SourceNestedPinReading.denotation.
