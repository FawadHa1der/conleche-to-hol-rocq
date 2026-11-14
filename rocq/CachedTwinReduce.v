(** The immediate opaque reduce* arm commutes with actual equal views:
    same error, or the same single constant push and successor cache. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndexTwin SourceTwinOverlay SourcePushedFrom CachedState
 CachedReduceStage CachedPointwise CachedRelRun CachedViewDeclarations CachedViewReduceCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module CachedTwinReduce.
Theorem check p q a b cv value:CachedPointwise.Calls p q->SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedReduceStage.check p a cv value)(CachedReduceStage.check q b cv value).
Proof.
 intros Calls Twin;unfold CachedReduceStage.check.
 apply CachedRelRun.bind_same;[apply CachedViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro].
 apply CachedRelRun.bind_same;[apply CachedViewDeclarations.value;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply CachedRelRun.bind_same.
 - apply CachedViewReduceCertificate.check;[exact Calls|exact(SourceIndexTwin.find a b Twin)|apply SourceTwinOverlay.read;exact Twin].
 - intro;apply CachedRelRun.pure,SourcePushedFrom.push.
Qed.
End CachedTwinReduce.
Print Assumptions CachedTwinReduce.check.
