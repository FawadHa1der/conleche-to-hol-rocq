(** Exact weak-head loop congruence at arbitrary finite budgets. This is
    equality of executions and does not assume semantic cache validity. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedCoreCalls CachedGuards
 CachedNative CachedNormalLoop CachedPointwise CachedViewReads CachedViewNative.
Unset Implicit Arguments.
Module CachedViewNormal.
Import BlockInstallation CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem step d k l:(forall e,Same(k e)(l e))->forall e,
 Same(CachedNormalLoop.stepI p a d k e)(CachedNormalLoop.stepI q b d l e).
Proof.
 intros Next e;unfold CachedNormalLoop.stepI;apply bind_same;[exact(core p q Calls false d e)|intro head].
 apply bind_same;[apply CachedViewNative.reduce;assumption|intros[value|]];[apply Next|].
 apply bind_same;[apply CachedViewReads.unfold_definition;exact Read|intros[value|]];[apply Next|apply reflexive].
Qed.
Theorem loop budget:forall d e,Same(CachedNormalLoop.loopI p a d budget e)(CachedNormalLoop.loopI q b d budget e).
Proof.
 induction budget as[|budget IH];intros d e;[apply reflexive|].
 cbn[CachedNormalLoop.loopI];apply step;intro next;apply IH.
Qed.
Theorem body d e:Same(CachedNormalLoop.bodyI p a d e)(CachedNormalLoop.bodyI q b d e).
Proof. apply loop. Qed.
End Calls.
End CachedViewNormal.
Print Assumptions CachedViewNormal.body.
