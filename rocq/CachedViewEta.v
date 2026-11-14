(** Exact lambda eta certificate with its verified-only body type checks. *)
From ConLeche Require Import Syntax CachedState CachedCoreCalls CachedEtaCertificate
 CachedPointwise CachedViewMajorBranches.
Unset Implicit Arguments.
Module CachedViewEta.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem body mode d term cod A y:Same(CachedEtaCertificate.bodyI mode p d term cod A y)(CachedEtaCertificate.bodyI mode q d term cod A y).
Proof.
 unfold CachedEtaCertificate.bodyI;apply bind_same;[apply reflexive|intro x].
 apply bind_same;[apply(equal p q Calls)|intros[]];[|apply reflexive].
 destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[apply(infer p q Calls)|intro t1].
 apply bind_same;[apply reflexive|intro t2;apply(equal p q Calls)].
Qed.
Theorem with_type mode d A term y wtb:Same(CachedEtaCertificate.withI mode p d A term y wtb)(CachedEtaCertificate.withI mode q d A term y wtb).
Proof.
 unfold CachedEtaCertificate.withI;destruct wtb;try apply reflexive.
 apply bind_same;[apply(equal p q Calls)|intros[]];[apply body|apply reflexive].
Qed.
Theorem eta mode d A term y:Same(CachedEtaCertificate.etaI mode p d A term y)(CachedEtaCertificate.etaI mode q d A term y).
Proof.
 unfold CachedEtaCertificate.etaI;destruct(CoreCertificates.CoreCertificates.ioNeutral y);[|apply reflexive].
 apply bind_same;[apply CachedViewMajorBranches.major_type;exact Calls|intro;apply with_type].
Qed.
End Calls.
End CachedViewEta.
Print Assumptions CachedViewEta.eta.
