(** Exact structure eta/unit certificates and their ordered alternatives. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticStructures SourceDiagnosticStructures
 SourceDiagnosticStructures SourceDiagnosticPointwise CachedViewReads SourceDiagnosticViewMajorBranches CachedViewMajorGuards
 SourceDiagnosticViewIotaLists SourceDiagnosticViewFabrication SourceDiagnosticViewEqualityBasics.
Unset Implicit Arguments.
Module SourceDiagnosticViewStructure.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem eta_body d x y wtb:Same(SourceDiagnosticStructures.etaWithI p a d x y wtb)(SourceDiagnosticStructures.etaWithI q b d x y wtb).
Proof.
 unfold SourceDiagnosticStructures.etaWithI;destruct(getAppFn x);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 destruct(getAppFn wtb);try apply reflexive;rewrite Read.
 destruct(SourceIndex.find b n0)as[ci|];[destruct ci|];try apply reflexive.
 rewrite(CachedViewMajorGuards.tower a b Table).
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply reflexive|intros[]];[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewIotaLists.list_equal;exact Calls|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro projs];apply SourceDiagnosticViewIotaLists.list_equal;exact Calls.
Qed.
Theorem eta d x y:Same(SourceDiagnosticStructures.etaI p a d x y)(SourceDiagnosticStructures.etaI q b d x y).
Proof.
 unfold SourceDiagnosticStructures.etaI;rewrite(proj2(proj2(proj2(CachedViewReads.heads a b Read x)))).
 destruct(CachedGuards.CachedGuards.etaCtorShapeC b x);[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewMajorBranches.major_type;exact Calls|intro;apply eta_body].
Qed.
Theorem unit_body d wta y:Same(SourceDiagnosticStructures.unitWithI p a d wta y)(SourceDiagnosticStructures.unitWithI q b d wta y).
Proof.
 unfold SourceDiagnosticStructures.unitWithI;destruct(getAppFn wta);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewMajorBranches.major_type;exact Calls|intro wtb].
 destruct wtb;try apply reflexive;apply(equal p q Calls).
Qed.
Theorem unit d x y:Same(SourceDiagnosticStructures.unitI p a d x y)(SourceDiagnosticStructures.unitI q b d x y).
Proof.
 unfold SourceDiagnosticStructures.unitI;apply bind_same;[apply SourceDiagnosticViewMajorBranches.major_type;exact Calls|intro;apply unit_body].
Qed.
Theorem stuck d x y:Same(SourceDiagnosticStructures.stuckI p a d x y)(SourceDiagnosticStructures.stuckI q b d x y).
Proof.
 unfold SourceDiagnosticStructures.stuckI,SourceDiagnosticStructures.reverseI,SourceDiagnosticStructures.tailI.
 apply SourceDiagnosticViewEqualityBasics.alternative;[apply eta|].
 apply SourceDiagnosticViewEqualityBasics.alternative;[apply eta|].
 apply SourceDiagnosticViewEqualityBasics.alternative;[apply unit|apply SourceDiagnosticViewFabrication.proof_irrel;exact Calls].
Qed.
End Reads.
End SourceDiagnosticViewStructure.
Print Assumptions SourceDiagnosticViewStructure.stuck.
