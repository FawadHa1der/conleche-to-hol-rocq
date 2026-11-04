(** The actual equality tail after lazy unfolding becomes stuck: matching
    projection pairs first, then stuck certificates or full core normalization
    with the unchanged-pair guard. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreReduction CoreDefEq CoreKnot
  ResultRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedStuckEquality CachedLazyProjection CachedPairNormalization CachedAlternatives.
Unset Implicit Arguments.
Module CachedEqualityTail.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq CachedAlternatives.
Definition afterI mode r fe d a b a2 b2:=if eqExpr a2 a&&eqExpr b2 b then
  CachedStuckEquality.stuckI mode r fe d a b else CachedCoreCalls.defeq r d a2 b2.
Definition after mode r env d a b a2 b2:=if eqExpr a2 a&&eqExpr b2 b then
  defeqStuck mode r env d a b else CoreReduction.defeq r env d a2 b2.
Definition fallbackI mode r fe d a b:=if negb(headIsProj a)&&negb(headIsProj b)then
  CachedStuckEquality.stuckI mode r fe d a b else CachedPairNormalization.runI r false d(afterI mode r fe d a b)a b.
Definition fallback mode r env d a b:=if negb(headIsProj a)&&negb(headIsProj b)then
  defeqStuck mode r env d a b else CachedPairNormalization.run r env false d(after mode r env d a b)a b.
Definition tailI mode r fe d a b:=orElseI(CachedLazyProjection.pairI mode r fe d a b)(fallbackI mode r fe d a b).
Definition tail mode r env d a b:=orElse(defeqProjPair mode r env d a b)(fallback mode r env d a b).
Lemma after_refines:forall p q,CallsRefine p q ->forall mode env d a b a2 b2,
  Refines(after mode p env d a b a2 b2)(after mode q env d a b a2 b2).
Proof.
  intros;unfold after;destruct(eqExpr a2 a&&eqExpr b2 b);[apply EqualityRefinement.stuck|apply equal_refines];assumption.
Qed.
Lemma fallback_refines:forall p q,CallsRefine p q ->forall mode env d a b,
  Refines(fallback mode p env d a b)(fallback mode q env d a b).
Proof.
  intros;unfold fallback;destruct(negb(headIsProj a)&&negb(headIsProj b));[apply EqualityRefinement.stuck;assumption|].
  unfold CachedPairNormalization.run;apply bind_refines;[apply core_refines;assumption|intro a2].
  apply bind_refines;[apply core_refines;assumption|intro b2];apply after_refines;assumption.
Qed.
Lemma refines:forall p q,CallsRefine p q ->forall mode env d a b,
  Refines(tail mode p env d a b)(tail mode q env d a b).
Proof.
  intros;unfold tail,orElse;apply bind_refines;[apply EqualityRefinement.projection_pair;assumption|intro v;destruct v;[apply reflexive|apply fallback_refines;assumption]].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma after_simulation:forall s d a b a2 b2 v out,CSOK mode env s ->Frame d a ->Frame d b ->Frame d a2 ->Frame d b2 ->
  afterI mode r fe d a b a2 b2 s=ret(v,out) ->CSOK mode env out /\exists fuel,
    after mode(CoreKnot.pureKnot mode fuel)env d a b a2 b2=ret v.
Proof.
  intros s d a b a2 b2 v out hs ha hb ha2 hb2 hr;unfold afterI in hr;unfold after.
  destruct(eqExpr a2 a&&eqExpr b2 b).
  - eapply CachedStuckEquality.simulation;[exact lookup|exact projections|exact calls|exact hs|exact ha|exact hb|exact hr].
  - eapply CachedFramedCalls.comparison;[exact calls|exact hs|exact ha2|exact hb2|exact hr].
Qed.
Lemma fallback_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  fallbackI mode r fe d a b s=ret(v,out) ->CSOK mode env out /\exists fuel,fallback mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold fallbackI in hr;unfold fallback.
  destruct(negb(headIsProj a)&&negb(headIsProj b)).
  - eapply CachedStuckEquality.simulation;[exact lookup|exact projections|exact calls|exact hs|exact ha|exact hb|exact hr].
  - eapply CachedPairNormalization.simulation;[exact calls| | |exact hs|exact ha|exact hb|exact hr].
    + intros;apply after_refines;apply CoreFuelMonotonicity.all_slots;assumption.
    + intros;eapply after_simulation;[exact H|exact ha|exact hb|exact H0|exact H1|exact H2].
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  tailI mode r fe d a b s=ret(v,out) ->CSOK mode env out /\exists fuel,tail mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold tailI in hr;unfold tail.
  eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply EqualityRefinement.projection_pair;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply fallback_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedLazyProjection.pair_simulation;[exact lookup|exact projections|exact calls|exact scopes|exact H|exact ha|exact hb|exact H0].
  - intros;eapply fallback_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
End Simulation.
End CachedEqualityTail.
Print Assumptions CachedEqualityTail.simulation.
