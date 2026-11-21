(** Exact recursor fire checks, preserving comparison order and all
    rejection paths at equal lookup views and recursive callbacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall IotaExecution SourceIndex SourceDiagnosticState SourceDiagnosticCore CachedFireCheck SourceDiagnosticFire SourceDiagnosticPointwise
 SourceDiagnosticViewReads SourceDiagnosticViewIotaLists SourceDiagnosticViewIotaCertificates.
Unset Implicit Arguments.
Module SourceDiagnosticViewFire.
Import BlockInstallation IotaExecution SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Lemma never_prop cvj us:CachedFireCheck.neverPropF a cvj us=CachedFireCheck.neverPropF b cvj us.
Proof. unfold CachedFireCheck.neverPropF;destruct(getAppFn(piResult(cv_type cvj)));try reflexivity;rewrite Read;reflexivity. Qed.
Lemma case3 rl cvj us:CachedFireCheck.case3F a rl cvj us=CachedFireCheck.case3F b rl cvj us.
Proof. unfold CachedFireCheck.case3F;rewrite never_prop;reflexivity. Qed.
Theorem tail d cj usj mI rP cnP args margs:
 Same(SourceDiagnosticFire.tailI p a d cj usj mI rP cnP args margs)(SourceDiagnosticFire.tailI q b d cj usj mI rP cnP args margs).
Proof.
 unfold SourceDiagnosticFire.tailI;apply bind_same;[apply SourceDiagnosticViewReads.types;exact Read|intro ty].
 apply bind_same;[apply SourceDiagnosticViewIotaCertificates.full;exact Calls|intros[]];[|apply reflexive].
 apply SourceDiagnosticViewIotaLists.index;exact Calls.
Qed.
Theorem fire mode d cv mI rP rl cj cvj us usj args margs:
 Same(SourceDiagnosticFire.fireCheckI mode p a d cv mI rP rl cj cvj us usj args margs)
     (SourceDiagnosticFire.fireCheckI mode q b d cv mI rP rl cj cvj us usj args margs).
Proof.
 unfold SourceDiagnosticFire.fireCheckI;destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[apply reflexive|intro cmpLvls];rewrite case3.
 destruct(CachedFireCheck.case3F b rl cvj cmpLvls);[|apply reflexive].
 apply bind_same;[apply reflexive|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro cmpArgs].
 apply bind_same;[apply SourceDiagnosticViewIotaLists.list_equal;exact Calls|intros[]];[apply tail|apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewFire.
Print Assumptions SourceDiagnosticViewFire.fire.
