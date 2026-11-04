(** Complete actual cached definitional-equality body. Every source branch,
    short circuit, normalization grade and cache successor is preserved.
    Recursive six-slot calls remain the explicit Related interface. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreReduction CoreCertificates CoreDefEq CoreKnot
  ResultRefinement CertificateRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedEqualityBasics CachedAlternatives CachedQuickFallback CachedPropositionCertificate
  CachedLazyLoop CachedPairNormalization CachedEqualityTail.
Unset Implicit Arguments.
Module CachedEqualityBody.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq CachedAlternatives.
Local Opaque defeqLoopFuel.
Definition lazyI mode r fe d a b:CheckCM bool:=bindC(CachedLazyLoop.loopI mode r fe d defeqLoopFuel a b)(fun lr=>
  match lr with Verdict v=>retC v|Stuck a1 b1=>CachedEqualityTail.tailI mode r fe d a1 b1 end).
Definition lazy mode r env d a b:Result bool:=lr<-lazyDeltaReduction mode r env d defeqLoopFuel a b;;
  match lr with Verdict v=>ret v|Stuck a1 b1=>CachedEqualityTail.tail mode r env d a1 b1 end.
Definition normalizedI mode r fe d a b:=CachedQuickFallback.runI mode r d a b(lazyI mode r fe d a b).
Definition normalized mode r env d a b:=CachedQuickFallback.run mode r env d a b(lazy mode r env d a b).
Definition normalizeI mode r fe d a b:=CachedPairNormalization.runI r true d(normalizedI mode r fe d)a b.
Definition normalize mode r env d a b:=CachedPairNormalization.run r env true d(normalized mode r env d)a b.
Definition propI mode r fe d a b:=orElseI(CachedPropositionCertificate.propI r fe d a b)(normalizeI mode r fe d a b).
Definition prop mode r env d a b:=orElse(CoreCertificates.propIrrel r env d a b)(normalize mode r env d a b).
Definition frontI mode r fe d a b:=CachedQuickFallback.runI mode r d a b(propI mode r fe d a b).
Definition front mode r env d a b:=CachedQuickFallback.run mode r env d a b(prop mode r env d a b).
Definition boolI mode r d a b:=if isBoolTrue b&&(eager mode||negb(hasFvar a))then CachedEqualityBasics.boolTrueShortcutI r d a else retC false.
Definition boolPure mode r env d a b:=if isBoolTrue b&&(eager mode||negb(hasFvar a))then boolTrueShortcut r env d a else ret false.
Definition bodyI mode r fe d a b:=if eqExpr a b then retC true else orElseI(boolI mode r d a b)(frontI mode r fe d a b).
Definition body mode r env d a b:=if eqExpr a b then ret true else orElse(boolPure mode r env d a b)(front mode r env d a b).
Lemma reference:forall mode r env d a b,body mode r env d a b=defeqBody mode r env d a b.
Proof. reflexivity. Qed.
Lemma lazy_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(lazy mode p env d a b)(lazy mode q env d a b).
Proof.
  intros;unfold lazy;apply bind_refines;[apply EqualityRefinement.delta_loop;assumption|intro lr;destruct lr;[apply reflexive|apply CachedEqualityTail.refines;assumption]].
Qed.
Lemma normalized_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(normalized mode p env d a b)(normalized mode q env d a b).
Proof. intros;apply CachedQuickFallback.refines;[assumption|apply lazy_refines;assumption]. Qed.
Lemma normalize_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(normalize mode p env d a b)(normalize mode q env d a b).
Proof.
  intros;unfold normalize,CachedPairNormalization.run;apply bind_refines;[apply core_refines;assumption|intro a'].
  apply bind_refines;[apply core_refines;assumption|intro b'];apply normalized_refines;assumption.
Qed.
Lemma prop_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(prop mode p env d a b)(prop mode q env d a b).
Proof.
  intros;unfold prop,orElse;apply bind_refines;[apply CertificateRefinement.proposition_irrelevance;assumption|intro v;destruct v;[apply reflexive|apply normalize_refines;assumption]].
Qed.
Lemma front_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(front mode p env d a b)(front mode q env d a b).
Proof. intros;apply CachedQuickFallback.refines;[assumption|apply prop_refines;assumption]. Qed.
Lemma bool_refines:forall p q,CallsRefine p q ->forall mode env d a b,Refines(boolPure mode p env d a b)(boolPure mode q env d a b).
Proof. intros;unfold boolPure;destruct(isBoolTrue b&&(eager mode||negb(hasFvar a)));[apply EqualityRefinement.bool_shortcut;assumption|apply reflexive]. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis tables:forall n,SourceIndex.findTable fe n=Env_findTable env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Proof. intros;unfold SourceIndex.findProj,Env_findProj;rewrite tables;reflexivity. Qed.
Lemma lazy_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->lazyI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,lazy mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold lazyI,bindC in hr;apply bind_ok in hr as[[lr post][hl hr]];cbn[fst snd]in hr.
  destruct(CachedLazyLoop.simulation mode env fe r lookup calls scopes defeqLoopFuel s d a b lr post hs ha hb hl)as[hp[hfl[fl hpl]]].
  destruct lr as[answer|a1 b1].
  - inversion hr;subst;split;[exact hp|exists fl;unfold lazy;rewrite hpl;reflexivity].
  - destruct hfl as[ha1 hb1];destruct(CachedEqualityTail.simulation mode env fe r lookup projections calls scopes post d a1 b1 v out hp ha1 hb1 hr)as[ho[ft hpt]].
    split;[exact ho|exists(Nat.max fl ft)];unfold lazy.
    rewrite(EqualityRefinement.delta_loop _ _(CoreFuelMonotonicity.all_slots fl(Nat.max fl ft)(Nat.le_max_l fl ft)mode)defeqLoopFuel mode env d a b(Stuck a1 b1)hpl);cbn[bind ret].
    exact(CachedEqualityTail.refines _ _(CoreFuelMonotonicity.all_slots ft(Nat.max fl ft)(Nat.le_max_r fl ft)mode)mode env d a1 b1 v hpt).
Qed.
Lemma normalized_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->normalizedI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,normalized mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;eapply CachedQuickFallback.simulation;[exact calls| | |exact hs|exact ha|exact hb|exact hr].
  - intros;apply lazy_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply lazy_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
Lemma normalize_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->normalizeI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,normalize mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;eapply CachedPairNormalization.simulation;[exact calls| | |exact hs|exact ha|exact hb|exact hr].
  - intros;apply normalized_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply normalized_simulation;[exact H|exact H0|exact H1|exact H2].
Qed.
Lemma prop_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->propI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,prop mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold propI in hr;unfold prop;eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply CertificateRefinement.proposition_irrelevance;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply normalize_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedPropositionCertificate.simulation;[exact lookup|exact tables|exact calls|exact H|exact ha|exact hb|exact H0].
  - intros;eapply normalize_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
Lemma front_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->frontI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,front mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;eapply CachedQuickFallback.simulation;[exact calls| | |exact hs|exact ha|exact hb|exact hr].
  - intros;apply prop_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply prop_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
Lemma bool_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->boolI mode r d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,boolPure mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hr;unfold boolI in hr;unfold boolPure;destruct(isBoolTrue b&&(eager mode||negb(hasFvar a))).
  - eapply CachedEqualityBasics.boolean;[exact calls|exact hs|exact ha|exact hr].
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->bodyI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,defeqBody mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold bodyI in hr;setoid_rewrite <-reference;unfold body.
  destruct(eqExpr a b);[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply bool_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply front_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply bool_simulation;[exact H|exact ha|exact H0].
  - intros;eapply front_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
End Simulation.
End CachedEqualityBody.
Print Assumptions CachedEqualityBody.reference.
Print Assumptions CachedEqualityBody.simulation.
