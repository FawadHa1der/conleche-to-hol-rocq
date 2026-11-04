(** Close every recursive interface for the actual six-slot memoized
    executable knot. Successful queries preserve CSOK and reproduce a finite
    pure source run. Depth-independent insertion is proved, not postulated. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreDefEq CoreKnot SpinalInference SourceFrame SourceScopes SourceProjectionFrames
  CachedState CachedEntry CachedInvariant CachedCoreCalls CachedFramedCalls CachedStoredFrames CachedIotaFrames
  CachedInferenceBody CachedInferenceSimulation CachedCoreLoop CachedNormalLoop CachedEqualityBody CachedExecutable CachedMemoInvariant CachedEagerSimulation.
Unset Implicit Arguments.
Module CachedKnotSimulation.
Import BlockInstallation SourceFrame CachedState CachedEntry CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreDefEq.defeqLoopFuel CoreDefEq.lamsFuel CoreKnot.checkFuel CachedInferenceBody.peelFuel.
Section Knot.
Variables(env:Env)(fe:SourceIndex.Indexed).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis tables:forall n,SourceIndex.findTable fe n=Env_findTable env n.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Lemma projection_lookup:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Proof. intros;unfold SourceIndex.findProj,Env_findProj;rewrite tables;reflexivity. Qed.
Lemma equality_memo:forall mode r,CachedFramedCalls.Related mode env r ->
  CachedFramedCalls.Binary mode env false(memoBI(CachedEqualityBody.bodyI mode r fe)).
Proof.
  intros mode r calls;apply CachedMemoInvariant.boolean;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|].
  intros s d a b v post hs ha hb hr.
  destruct(CachedEqualityBody.simulation mode env fe r lookup tables calls scopes s d a b v post hs ha hb hr)as[hp[fuel hf]].
  split;[exact hp|exists(S fuel);exact hf].
Qed.
Theorem related:forall fuel mode,CachedFramedCalls.Related mode env(CachedExecutable.knot mode fe fuel).
Proof.
  induction fuel as[|fuel ih];intro mode.
  - constructor;intros;unfold CachedFramedCalls.Unary,CachedFramedCalls.Binary;intros;discriminate.
  - pose proof(ih mode)as calls;constructor.
    + intro cheap;change(CachedFramedCalls.Unary mode env(if cheap then Cheap else Core)
        (memoEI(if cheap then Cheap else Core)(CachedCoreLoop.bodyI mode(CachedExecutable.knot mode fe fuel)fe cheap))).
      apply CachedMemoInvariant.unary;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|].
      intros s d e v post hs he hr.
      destruct(CachedCoreLoop.body_simulation mode env fe _ lookup projection_lookup calls scopes rules_scope rhs_scope s cheap d e v post hs he hr)as[hp[hfv[f hf]]].
      split;[exact hp|exists f;destruct cheap;exact hf].
    + change(CachedFramedCalls.Unary mode env Whnf(memoEI Whnf(CachedNormalLoop.bodyI(CachedExecutable.knot mode fe fuel)fe))).
      apply CachedMemoInvariant.unary;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|].
      intros s d e v post hs he hr.
      destruct(CachedNormalLoop.body_simulation mode env fe _ lookup calls scopes s d e v post hs he hr)as[hp[hfv[f hf]]].
      split;[exact hp|exists f;exact hf].
    + change(CachedFramedCalls.Unary mode env Infer(memoEI Infer(CachedInferenceBody.inferBodyI(CachedExecutable.knot mode fe fuel)fe))).
      apply CachedMemoInvariant.unary;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|].
      intros s d e v post hs he hr.
      exact(CachedInferenceSimulation.body mode env _ calls fe lookup projection_lookup true CachedInferenceBody.peelFuel s d e v post hs he hr).
    + apply equality_memo;exact calls.
    + change(CachedFramedCalls.Binary mode env true(fun d a b=>withEagerMemos(CoreDefEq.eager mode)
        (memoBI(CachedEqualityBody.bodyI(CoreDefEq.toEager mode)(CachedExecutable.knot(CoreDefEq.toEager mode)fe fuel)fe)d a b))).
      apply CachedEagerSimulation.transaction,equality_memo,ih.
    + change(CachedFramedCalls.Unary mode env InferIO(memoEI InferIO(CachedInferenceBody.inferBodyIOI(CachedExecutable.knot mode fe fuel)fe))).
      apply CachedMemoInvariant.unary;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|].
      intros s d e v post hs he hr.
      exact(CachedInferenceSimulation.body mode env _ calls fe lookup projection_lookup false CachedInferenceBody.peelFuel s d e v post hs he hr).
Qed.
Theorem core_related:forall mode,CachedFramedCalls.Related mode env(CachedExecutable.core mode fe).
Proof. intros;apply related. Qed.
End Knot.
End CachedKnotSimulation.
Print Assumptions CachedKnotSimulation.related.
Print Assumptions CachedKnotSimulation.core_related.
