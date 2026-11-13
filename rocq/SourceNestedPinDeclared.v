(** Auxiliary pin substitution needs universe support only for the closed
    reading checked in the generated signature, not erased fvar annotations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping StoredNestedPins IotaExecution CachedTelescopeSyntax ListInstantiation BulkFold
  SourceBulkReading HoleMono SourceFrame CachedStoredFrames UniverseRuleReading SourceNestedPinReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPinDeclared.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping.
Import SourceNestedPinReading.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env).
Theorem reading:forall theta ks us dep rho args e,
  length us=length ks->fvarRange e<=length args->allLevelParamsDefined ks(readAt(length args)e)=true->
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
      declared arity theta _)).
  - rewrite CachedStoredFrames.levels_fvar;apply close_free.
  - apply Forall_rev;exact bounded.
Qed.
Theorem denotation:forall theta ks us dep rho args e,
  length us=length ks->fvarRange e<=length args->allLevelParamsDefined ks(readAt(length args)e)=true->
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
      declared arity theta _)).
  - rewrite CachedStoredFrames.levels_fvar;apply close_free.
  - apply Forall_rev;exact bounded.
  - apply Forall_rev;exact ready.
Qed.
End Reading.
End SourceNestedPinDeclared.
Print Assumptions SourceNestedPinDeclared.reading.
Print Assumptions SourceNestedPinDeclared.denotation.
