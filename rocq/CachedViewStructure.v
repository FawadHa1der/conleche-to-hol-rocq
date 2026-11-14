(** Exact structure eta/unit certificates and their ordered alternatives. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedStructureBody CachedStructureCertificates
 CachedStuckCertificates CachedPointwise CachedViewReads CachedViewMajorBranches CachedViewMajorGuards
 CachedViewIotaLists CachedViewFabrication CachedViewEqualityBasics.
Unset Implicit Arguments.
Module CachedViewStructure.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem eta_body d x y wtb:Same(CachedStructureBody.etaWithI p a d x y wtb)(CachedStructureBody.etaWithI q b d x y wtb).
Proof.
 unfold CachedStructureBody.etaWithI;destruct(getAppFn x);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 destruct(getAppFn wtb);try apply reflexive;rewrite Read.
 destruct(SourceIndex.find b n0)as[ci|];[destruct ci|];try apply reflexive.
 rewrite(CachedViewMajorGuards.tower a b Table).
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply reflexive|intros[]];[|apply reflexive].
 apply bind_same;[apply CachedViewIotaLists.list_equal;exact Calls|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro projs];apply CachedViewIotaLists.list_equal;exact Calls.
Qed.
Theorem eta d x y:Same(CachedStructureCertificates.etaI p a d x y)(CachedStructureCertificates.etaI q b d x y).
Proof.
 unfold CachedStructureCertificates.etaI;rewrite(proj2(proj2(proj2(CachedViewReads.heads a b Read x)))).
 destruct(CachedGuards.CachedGuards.etaCtorShapeC b x);[|apply reflexive].
 apply bind_same;[apply CachedViewMajorBranches.major_type;exact Calls|intro;apply eta_body].
Qed.
Theorem unit_body d wta y:Same(CachedStructureCertificates.unitWithI p a d wta y)(CachedStructureCertificates.unitWithI q b d wta y).
Proof.
 unfold CachedStructureCertificates.unitWithI;destruct(getAppFn wta);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply CachedViewMajorBranches.major_type;exact Calls|intro wtb].
 destruct wtb;try apply reflexive;apply(equal p q Calls).
Qed.
Theorem unit d x y:Same(CachedStructureCertificates.unitI p a d x y)(CachedStructureCertificates.unitI q b d x y).
Proof.
 unfold CachedStructureCertificates.unitI;apply bind_same;[apply CachedViewMajorBranches.major_type;exact Calls|intro;apply unit_body].
Qed.
Theorem stuck d x y:Same(CachedStuckCertificates.stuckI p a d x y)(CachedStuckCertificates.stuckI q b d x y).
Proof.
 unfold CachedStuckCertificates.stuckI,CachedStuckCertificates.reverseI,CachedStuckCertificates.tailI.
 apply CachedViewEqualityBasics.alternative;[apply eta|].
 apply CachedViewEqualityBasics.alternative;[apply eta|].
 apply CachedViewEqualityBasics.alternative;[apply unit|apply CachedViewFabrication.proof_irrel;exact Calls].
Qed.
End Reads.
End CachedViewStructure.
Print Assumptions CachedViewStructure.stuck.
