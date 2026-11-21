(** Exact in-block and outside-class discovery under pointwise reads.
    The class-slot reader is treated extensionally without funext. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity BlockLookupCongruence SourceIndex SourceDiagnosticRecTargets SourceDiagnosticRecChecks
 SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewClassComparison.
Unset Implicit Arguments.
Module SourceDiagnosticViewClassReads.
Import SourceDiagnosticRecTargets SourceDiagnosticRecChecks SourceDiagnosticPointwise.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem ctors i:targetCtorsOf a i=targetCtorsOf b i.
Proof. unfold targetCtorsOf;apply BlockLookupCongruence.container;exact Read. Qed.
Theorem outside i us ds:Same(targetOutsideInst a i us ds)(targetOutsideInst b i us ds).
Proof. unfold targetOutsideInst;rewrite Read;apply reflexive. Qed.
Theorem major shape cs pfvs fvs mty:Same(targetMajorOf a shape cs pfvs fvs mty)(targetMajorOf b shape cs pfvs fvs mty).
Proof.
 unfold targetMajorOf;destruct(getAppFn mty);try apply reflexive.
 destruct(BlockParts.InductiveBlocks.findNameIdx _ _);[apply reflexive|].
 apply bind_same;[apply reflexive|intro].
 rewrite ctors;apply bind_same;[apply reflexive|intro].
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply outside|intro;apply reflexive].
Qed.
Theorem parameters shape i:classNPcOf shape a i=classNPcOf shape b i.
Proof. unfold classNPcOf;rewrite Read;reflexivity. Qed.
Theorem former cvs m:Same(classFormerTy a cvs m)(classFormerTy b cvs m).
Proof. unfold classFormerTy;rewrite Read;apply reflexive. Qed.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Theorem majors shape cs pfvs keys:Same(classMajors p a shape cs pfvs keys)(classMajors q b shape cs pfvs keys).
Proof.
 induction keys;[apply reflexive|].
 cbn[classMajors];apply bind_same;[apply major|intro].
 apply bind_same;[apply SourceDiagnosticViewClassComparison.pins;exact Ops|intro].
 apply bind_same;[exact IHkeys|intro;apply reflexive].
Qed.
Theorem classes shape params cs:Same(checkBlockClasses p a shape params cs)(checkBlockClasses q b shape params cs).
Proof.
 unfold checkBlockClasses;rewrite(BlockLookupCongruence.reader _ _(parameters shape)).
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply majors|intro;apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewClassReads.
Print Assumptions SourceDiagnosticViewClassReads.classes.
