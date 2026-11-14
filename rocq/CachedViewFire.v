(** Exact recursor fire checks, preserving comparison order and all
    rejection paths at equal lookup views and recursive callbacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall IotaExecution SourceIndex CachedState CachedCoreCalls CachedFireCheck CachedPointwise
 CachedViewReads CachedViewIotaLists CachedViewIotaCertificates.
Unset Implicit Arguments.
Module CachedViewFire.
Import BlockInstallation IotaExecution CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Lemma never_prop cvj us:CachedFireCheck.neverPropF a cvj us=CachedFireCheck.neverPropF b cvj us.
Proof. unfold CachedFireCheck.neverPropF;destruct(getAppFn(piResult(cv_type cvj)));try reflexivity;rewrite Read;reflexivity. Qed.
Lemma case3 rl cvj us:CachedFireCheck.case3F a rl cvj us=CachedFireCheck.case3F b rl cvj us.
Proof. unfold CachedFireCheck.case3F;rewrite never_prop;reflexivity. Qed.
Theorem tail d cj usj mI rP cnP args margs:
 Same(CachedFireCheck.tailI p a d cj usj mI rP cnP args margs)(CachedFireCheck.tailI q b d cj usj mI rP cnP args margs).
Proof.
 unfold CachedFireCheck.tailI;apply bind_same;[apply CachedViewReads.types;exact Read|intro ty].
 apply bind_same;[apply CachedViewIotaCertificates.full;exact Calls|intros[]];[|apply reflexive].
 apply CachedViewIotaLists.index;exact Calls.
Qed.
Theorem fire mode d cv mI rP rl cj cvj us usj args margs:
 Same(CachedFireCheck.fireCheckI mode p a d cv mI rP rl cj cvj us usj args margs)
     (CachedFireCheck.fireCheckI mode q b d cv mI rP rl cj cvj us usj args margs).
Proof.
 unfold CachedFireCheck.fireCheckI;destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[apply reflexive|intro cmpLvls];rewrite case3.
 destruct(CachedFireCheck.case3F b rl cvj cmpLvls);[|apply reflexive].
 apply bind_same;[apply reflexive|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro cmpArgs].
 apply bind_same;[apply CachedViewIotaLists.list_equal;exact Calls|intros[]];[apply tail|apply reflexive].
Qed.
End Reads.
End CachedViewFire.
Print Assumptions CachedViewFire.fire.
