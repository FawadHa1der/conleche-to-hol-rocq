(** Actual stuck-term equality dispatcher, with ordered structure/proof
    fallback after failed constant, application and lambda certificates. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreReduction CoreCertificates CoreDefEq CoreKnot
  ResultRefinement CertificateRefinement CoreFuelMonotonicity SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedIndexedInference CachedLiteralReduction CachedCongruence
  CachedEtaCertificate CachedStuckCertificates CachedAlternatives CachedProofIrrelevance.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStuckEquality.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant ResultRefinement CachedAlternatives.
Definition stuckI mode r fe d a b:CheckCM bool:=match a,b with
  |ELit(LitStr st),EApp(EConst cO[])x=>if Name_eqb cO stringOfListName&&CachedIndexedInference.strLitSupportedF fe then
    CachedCoreCalls.defeq r d(strLitToConstructor st)b else CachedStuckCertificates.stuckI r fe d a b
  |EApp(EConst cO[])x,ELit(LitStr st)=>if Name_eqb cO stringOfListName&&CachedIndexedInference.strLitSupportedF fe then
    CachedCoreCalls.defeq r d a(strLitToConstructor st)else CachedStuckCertificates.stuckI r fe d a b
  |EFVar i _,EFVar j _=>if i=?j then retC true else CachedStuckCertificates.stuckI r fe d a b
  |EConst n us,EConst n' us'=>orElseI(CachedCongruence.constantsI n us n' us')(CachedStuckCertificates.stuckI r fe d a b)
  |EApp _ _,EApp _ _=>orElseI(CachedCongruence.appsI r d a b)(CachedStuckCertificates.stuckI r fe d a b)
  |ELam ty body,_=>orElseI(CachedEtaCertificate.etaI mode r d ty body b)(CachedStuckCertificates.stuckI r fe d a b)
  |_,ELam ty body=>orElseI(CachedEtaCertificate.etaI mode r d ty body a)(CachedStuckCertificates.stuckI r fe d a b)
  |_,_=>CachedStuckCertificates.stuckI r fe d a b end.
Definition stuck mode r env d a b:Result bool:=match a,b with
  |ELit(LitStr st),EApp(EConst cO[])x=>if Name_eqb cO stringOfListName&&strLitSupported env then
    CoreReduction.defeq r env d(strLitToConstructor st)b else CoreCertificates.stuckIrrel r env d a b
  |EApp(EConst cO[])x,ELit(LitStr st)=>if Name_eqb cO stringOfListName&&strLitSupported env then
    CoreReduction.defeq r env d a(strLitToConstructor st)else CoreCertificates.stuckIrrel r env d a b
  |EFVar i _,EFVar j _=>if i=?j then ret true else CoreCertificates.stuckIrrel r env d a b
  |EConst n us,EConst n' us'=>orElse(CachedCongruence.constants n us n' us')(CoreCertificates.stuckIrrel r env d a b)
  |EApp _ _,EApp _ _=>orElse(CachedCongruence.apps r env d a b)(CoreCertificates.stuckIrrel r env d a b)
  |ELam ty body,_=>orElse(CoreCertificates.etaCert mode r env d ty body b)(CoreCertificates.stuckIrrel r env d a b)
  |_,ELam ty body=>orElse(CoreCertificates.etaCert mode r env d ty body a)(CoreCertificates.stuckIrrel r env d a b)
  |_,_=>CoreCertificates.stuckIrrel r env d a b end.
Lemma app_reference:forall r env d a b fallback,
  orElse(CachedCongruence.apps r env d a b)fallback=
  (if length(getAppArgs a)=?length(getAppArgs b)then
    eh<-CoreReduction.defeq r env d(getAppFn a)(getAppFn b);;if eh then
      es<-CoreCertificates.defEqList r env d(getAppArgs a)(getAppArgs b);;if es then ret true else fallback
      else fallback else fallback).
Proof.
  intros;unfold CachedCongruence.apps,orElse;destruct(length(getAppArgs a)=?length(getAppArgs b));[|reflexivity].
  rewrite CachedProofIrrelevance.bind_assoc;apply CachedStructureCertificates.CachedStructureCertificates.bind_congr;intro ok;destruct ok;reflexivity.
Qed.
Lemma reference:forall mode r env d a b,stuck mode r env d a b=CoreDefEq.defeqStuck mode r env d a b.
Proof.
  intros;destruct a;destruct b;cbn[stuck CoreDefEq.defeqStuck];try reflexivity.
  - unfold CachedCongruence.constants,orElse;destruct(Name_eqb n n0);reflexivity.
  - destruct a1;try apply app_reference;destruct l;apply app_reference.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma fallback:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->CachedStuckCertificates.stuckI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof. intros;eapply CachedStuckCertificates.simulation;[exact lookup|exact projections|exact calls|exact H|exact H0|exact H1|exact H2]. Qed.
Lemma alternative:forall d a b first(firstPure:nat->Result bool),Frame d a ->Frame d b ->
  (forall f F,f<=F ->Refines(firstPure f)(firstPure F)) ->
  (forall s v out,CSOK mode env s ->first s=ret(v,out) ->CSOK mode env out /\exists f,firstPure f=ret v) ->
  forall s v out,CSOK mode env s ->orElseI first(CachedStuckCertificates.stuckI r fe d a b)s=ret(v,out) ->
  CSOK mode env out /\exists f,orElse(firstPure f)(CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode f)env d a b)=ret v.
Proof.
  intros d a b first firstPure ha hb mono sim s v out hs hr;eapply CachedAlternatives.simulation;[exact mono| |exact sim| |exact hs|exact hr].
  - intros;apply CertificateRefinement.stuck;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply fallback;[exact H|exact ha|exact hb|exact H0].
Qed.
Lemma constants:forall s d n us n' us' v out,CSOK mode env s ->Frame d(EConst n us) ->Frame d(EConst n' us') ->
  orElseI(CachedCongruence.constantsI n us n' us')(CachedStuckCertificates.stuckI r fe d(EConst n us)(EConst n' us'))s=ret(v,out) ->
  CSOK mode env out /\exists f,orElse(CachedCongruence.constants n us n' us')
    (CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode f)env d(EConst n us)(EConst n' us'))=ret v.
Proof.
  intros;eapply alternative;[exact H0|exact H1|intros;apply reflexive| |exact H|exact H2].
  intros;destruct(CachedCongruence.constant_simulation mode env s0 n us n' us' v0 out0 H3 H4)as[ho hp];split;[exact ho|exists 0;exact hp].
Qed.
Lemma applications:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  orElseI(CachedCongruence.appsI r d a b)(CachedStuckCertificates.stuckI r fe d a b)s=ret(v,out) ->
  CSOK mode env out /\exists f,orElse(CachedCongruence.apps(CoreKnot.pureKnot mode f)env d a b)
    (CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode f)env d a b)=ret v.
Proof.
  intros s d a b v out hs ha hb hr;eapply alternative;[exact ha|exact hb| | |exact hs|exact hr].
  - intros;apply CachedCongruence.apps_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedCongruence.app_simulation;[exact calls|exact H|exact ha|exact hb|exact H0].
Qed.
Lemma eta:forall s d a b A body neutral v out,CSOK mode env s ->Frame d a ->Frame d b ->Frame d(ELam A body) ->Frame d neutral ->
  orElseI(CachedEtaCertificate.etaI mode r d A body neutral)(CachedStuckCertificates.stuckI r fe d a b)s=ret(v,out) ->
  CSOK mode env out /\exists f,orElse(CoreCertificates.etaCert mode(CoreKnot.pureKnot mode f)env d A body neutral)
    (CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode f)env d a b)=ret v.
Proof.
  intros s d a b A body neutral v out hs ha hb hl hn hr;eapply alternative;[exact ha|exact hb| | |exact hs|exact hr].
  - intros;apply CertificateRefinement.eta;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedEtaCertificate.simulation;[exact calls|exact H|exact hl|exact hn|exact H0].
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->stuckI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.defeqStuck mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;setoid_rewrite <-reference.
  destruct a;destruct b;cbn[stuckI]in hr;cbn[stuck].
  all:repeat match goal with hr:context[match ?x with _=>_ end] |- _=>is_var x;destruct x end.
  all:try solve[eapply fallback;[exact hs|exact ha|exact hb|exact hr]].
  all:try solve[eapply eta;[exact hs|exact ha|exact hb|assumption|assumption|exact hr]].
  all:try solve[eapply applications;[exact hs|exact ha|exact hb|exact hr]].
  all:try solve[eapply constants;[exact hs|exact ha|exact hb|exact hr]].
  all:try rewrite(proj2(CachedIndexedInference.literals fe env lookup))in hr.
  all:match goal with hr:context[if ?c then _ else _] |- _=>destruct c end.
  all:try solve[inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  all:try solve[eapply fallback;[exact hs|exact ha|exact hb|exact hr]].
  all:eapply CachedFramedCalls.comparison;[exact calls|exact hs|first[exact ha|apply CachedLiteralReduction.str_frame]|first[exact hb|apply CachedLiteralReduction.str_frame]|exact hr].
Qed.
End Simulation.
End CachedStuckEquality.
Print Assumptions CachedStuckEquality.reference.
Print Assumptions CachedStuckEquality.simulation.
