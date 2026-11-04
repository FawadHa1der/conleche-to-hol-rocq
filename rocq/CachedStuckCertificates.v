(** Exact ordered structure eta, reverse eta, unit and proof-irrelevance
    alternatives from Cached/CoreC.lean, with every cache effect retained. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreCertificates CoreKnot
  CoreFuelMonotonicity ResultRefinement CertificateRefinement SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedProofIrrelevance CachedStructureCertificates CachedAlternatives.
Unset Implicit Arguments.
Module CachedStuckCertificates.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CachedAlternatives.
Definition tailI r fe d a b:=orElseI(CachedStructureCertificates.unitI r fe d a b)(CachedProofIrrelevance.proofIrrelI r d a b).
Definition tail r env d a b:=orElse(CoreCertificates.structUnitCert r env d a b)(CoreCertificates.proofIrrel r env d a b).
Definition reverseI r fe d a b:=orElseI(CachedStructureCertificates.etaI r fe d b a)(tailI r fe d a b).
Definition reverse r env d a b:=orElse(CoreCertificates.structEtaCert r env d b a)(tail r env d a b).
Definition stuckI r fe d a b:=orElseI(CachedStructureCertificates.etaI r fe d a b)(reverseI r fe d a b).
Lemma reference:forall r env d a b,
  orElse(CoreCertificates.structEtaCert r env d a b)(reverse r env d a b)=CoreCertificates.stuckIrrel r env d a b.
Proof. reflexivity. Qed.
#[local] Hint Resolve CertificateRefinement.structure_unit CertificateRefinement.structure_eta CertificateRefinement.proof_irrelevance:refinement.
Lemma tail_refines:forall p q,CallsRefine p q ->forall env d a b,Refines(tail p env d a b)(tail q env d a b).
Proof. intros;unfold tail,orElse;steps. Qed.
Lemma reverse_refines:forall p q,CallsRefine p q ->forall env d a b,Refines(reverse p env d a b)(reverse q env d a b).
Proof. intros;unfold reverse,tail,orElse;steps. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma tail_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->tailI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,tail(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold tailI in hr;unfold tail.
  eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply CertificateRefinement.structure_unit;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply CertificateRefinement.proof_irrelevance;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedStructureCertificates.unit_simulation;[exact lookup|exact calls|exact H|exact ha|exact hb|exact H0].
  - intros;eapply CachedProofIrrelevance.simulation;[exact calls|exact H|exact ha|exact hb|exact H0].
Qed.
Lemma reverse_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->reverseI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,reverse(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold reverseI in hr;unfold reverse.
  eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply CertificateRefinement.structure_eta;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply tail_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedStructureCertificates.eta_simulation;[exact lookup|exact projections|exact calls|exact H|exact hb|exact ha|exact H0].
  - intros;eapply tail_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->stuckI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreCertificates.stuckIrrel(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold stuckI in hr;setoid_rewrite <-reference.
  eapply CachedAlternatives.simulation;[| | | |exact hs|exact hr].
  - intros;apply CertificateRefinement.structure_eta;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;apply reverse_refines;apply CoreFuelMonotonicity.all_slots;assumption.
  - intros;eapply CachedStructureCertificates.eta_simulation;[exact lookup|exact projections|exact calls|exact H|exact ha|exact hb|exact H0].
  - intros;eapply reverse_simulation;[exact H|exact ha|exact hb|exact H0].
Qed.
End Simulation.
End CachedStuckCertificates.
Print Assumptions CachedStuckCertificates.simulation.
