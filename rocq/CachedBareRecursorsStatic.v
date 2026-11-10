(** Checked generated signatures establish all syntactic backing of the
    actual bare-recursion overlay. Its cached knot needs no assumed model
    or external inference contract. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts AcceptedBlockMetadata InductiveStageScopes SourceScopes
  SourceIndex SourceIndexOverlay BlockProjectionScopes StoredRulesScopeInstall StoredRhsScopeInstall
  CachedState CachedInvariant CachedStoredFrames CachedIotaFrames CachedFramedCalls CachedExecutable CachedKnotSimulation
  CachedBlockRecCheck CachedBlockStatic.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBareRecursorsStatic.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Theorem cons:forall env cv mi rp,CachedBlockStatic.Holds env->InductiveStageScopes.CVScoped cv->rp<=mi+1->
  CachedBlockStatic.Holds(mkEnv(CIRec cv mi rp[]::env_consts env)(env_tables env)).
Proof.
  intros env cv mi rp hs hc hp;constructor.
  - apply SourceScopes.cons;[exact(CachedBlockStatic.scopes env hs)|split;[exact hc|intros v hv;discriminate]].
  - apply StoredRulesScopeInstall.cons;[exact(CachedBlockStatic.rules env hs)|split;[exact hp|constructor]].
  - apply StoredRhsScopeInstall.cons;[exact(CachedBlockStatic.rhs env hs)|constructor].
  - exact(CachedBlockStatic.tables env hs).
Qed.
Theorem batch:forall rs p start env,CachedBlockStatic.Holds env->
  (forall j cv ni,nth_error rs j=Some(cv,ni)->InductiveStageScopes.CVScoped cv/\B.rulePrefixAt p(start+j)<=B.majorIdxAt p(start+j)+1)->
  CachedBlockStatic.Holds(B.consBlockRecsBare p start rs env).
Proof.
  intro rs;induction rs as[|[cv ni]rs ih];intros p start env hs hi;[exact hs|];cbn[B.consBlockRecsBare].
  apply ih.
  - destruct(hi 0 cv ni eq_refl)as[hc hp];rewrite Nat.add_0_r in hp;apply cons;assumption.
  - intros j v n hj;pose proof(hi(S j)v n hj)as h;replace(start+S j)with(S start+j)in h by lia;exact h.
Qed.
Theorem generated:forall ops env p g k incoming classes gens ms,CachedBlockStatic.Holds env->
  classRecTysOk ops env g k(B.bs_recs p)incoming classes=ret gens->
  CachedBlockStatic.Holds(classFeR p ms gens classes env).
Proof.
  intros ops env p g k incoming classes gens ms hs hr;unfold classFeR;apply batch;[exact hs|].
  intros j cv ni hj;rewrite nth_error_map in hj;destruct(nth_error(combine gens classes)j)as[[v c]|]eqn:hpair;[|discriminate].
  inversion hj;subst v ni;apply AcceptedBlockMetadata.combine_nth_inv in hpair as[hcv hclass].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ hr j cv hcv)as[rc[vi[c'[hrc[hvi[hc' hrun]]]]]].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hrun)as[htgt[hrp[hmi[hn[hl[hgen[hchecked hdeq]]]]]]].
  split;[exact(InductiveStageScopes.generated_scoped _ _ _ hchecked)|].
  cbn[Nat.add];unfold B.rulePrefixAt,B.majorIdxAt;rewrite(nth_error_nth _ _ B.defaultRec hrc),hmi;lia.
Qed.
Theorem tables:forall p ms cvs cls env n,
  SourceIndex.findTable(K.classFeROvl p ms cvs cls(SourceIndex.make env))n=Env_findTable(classFeR p ms cvs cls env)n.
Proof. intros;unfold K.classFeROvl,classFeR;rewrite K.bare_records;apply SourceIndexOverlay.table. Qed.
Theorem related:forall ops env p g k incoming classes gens ms,CachedBlockStatic.Holds env->
  classRecTysOk ops env g k(B.bs_recs p)incoming classes=ret gens->forall mode cachedFuel,
  CachedFramedCalls.Related mode(classFeR p ms gens classes env)
    (CachedExecutable.knot mode(K.classFeROvl p ms gens classes(SourceIndex.make env))cachedFuel).
Proof.
  intros ops env p g k incoming classes gens ms hs hr mode cachedFuel.
  pose proof(generated ops env p g k incoming classes gens ms hs hr)as ho.
  apply CachedKnotSimulation.related;[apply K.overlay_lookup|apply tables|
    exact(CachedBlockStatic.scopes _ ho)|exact(CachedBlockStatic.rules _ ho)|exact(CachedBlockStatic.rhs _ ho)|
    exact(CachedBlockStatic.projections _ ho)].
Qed.
End CachedBareRecursorsStatic.
Print Assumptions CachedBareRecursorsStatic.related.
