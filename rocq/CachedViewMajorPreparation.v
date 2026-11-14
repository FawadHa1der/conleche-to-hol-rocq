(** Complete major conversion and preparation congruence, including
    source K-first and literal/constructor/fallback branch order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex IotaExecution CachedState CachedCoreCalls CachedGuards
 CachedMajorConversion CachedMajorPreparation CachedPointwise CachedViewReads CachedViewMajorBranches CachedViewLiteralReduction.
Import ListNotations IotaExecution.
Unset Implicit Arguments.
Module CachedViewMajorPreparation.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem typed mode d branch rl cvj cnP T cvT caps major:
 Same(CachedMajorConversion.typedI mode p a d branch rl cvj cnP T cvT caps major)
     (CachedMajorConversion.typedI mode q b d branch rl cvj cnP T cvT caps major).
Proof.
 unfold CachedMajorConversion.typedI;apply bind_same;[apply CachedViewMajorBranches.major_type;exact Calls|intro tmaj].
 apply CachedViewMajorBranches.after;assumption.
Qed.
Theorem major mode d recName rules term:
 Same(CachedMajorConversion.majorToCtorI mode p a d recName rules term)(CachedMajorConversion.majorToCtorI mode q b d recName rules term).
Proof.
 unfold CachedMajorConversion.majorToCtorI;rewrite(proj1(CachedViewReads.heads a b Read term)).
 destruct(CachedGuards.isCtorAppC b term);[apply reflexive|].
 destruct rules as[|rl rest];[apply reflexive|];destruct rest;[|apply reflexive].
 rewrite Read;destruct(SourceIndex.find b(rr_ctor rl))as[ci|];[destruct ci|];try apply reflexive.
 destruct(getAppFn(piResult(cv_type val)));try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 destruct(rr_k rl);[apply typed|];destruct(rr_eta rl);[apply typed|].
 destruct(Name_eqb n MajorPreparation.MajorPreparation.andName);[apply typed|apply reflexive].
Qed.
Theorem fallback mode d recName rules term:
 Same(CachedMajorPreparation.fallbackI mode p a d recName rules term)(CachedMajorPreparation.fallbackI mode q b d recName rules term).
Proof.
 unfold CachedMajorPreparation.fallbackI;apply bind_same;[exact(normal p q Calls d term)|intro m0].
 apply bind_same;[apply CachedViewLiteralReduction.major;assumption|intro m1;apply major].
Qed.
Theorem prepare mode d recName rules term:
 Same(CachedMajorPreparation.prepareMajorI mode p a d recName rules term)(CachedMajorPreparation.prepareMajorI mode q b d recName rules term).
Proof.
 unfold CachedMajorPreparation.prepareMajorI;destruct(recRuleK rules).
 - apply bind_same;[apply major|intro mk];rewrite(proj1(CachedViewReads.heads a b Read mk)).
   destruct(CachedGuards.isCtorAppC b mk);[apply CachedViewLiteralReduction.major;assumption|apply reflexive].
 - apply bind_same;[destruct(CoreLiterals.CoreLiterals.isStrLit term);[apply reflexive|apply major]|intro me].
   rewrite(proj1(CachedViewReads.heads a b Read me));destruct(CachedGuards.isCtorAppC b me);[apply reflexive|apply fallback].
Qed.
End Reads.
End CachedViewMajorPreparation.
Print Assumptions CachedViewMajorPreparation.prepare.
