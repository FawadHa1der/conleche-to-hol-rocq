(** Full immediate native definition installation at twins, including
    structural and WF certificates, overlays, all failures and the push. *)
From ConLeche Require Import Syntax SourceIndexTwin SourceTwinOverlay SourcePushedFrom CachedState
 CachedNatDefinitionStage CachedPointwise CachedRelRun CachedViewDeclarations
 CachedViewNatEquations CachedViewWfChecks.
Unset Implicit Arguments.
Module CachedTwinNatDefinition.
Theorem check p q pins a b cv value hint:CachedPointwise.Calls p q->SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)
 (CachedNatDefinitionStage.check p pins a cv value hint)(CachedNatDefinitionStage.check q pins b cv value hint).
Proof.
 intros Calls Twin;unfold CachedNatDefinitionStage.check.
 apply CachedRelRun.bind_same;[apply CachedViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro].
 apply CachedRelRun.bind_same;[apply CachedViewDeclarations.value;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply CachedRelRun.bind_same.
 - apply CachedViewNatEquations.structural;[exact Calls|apply SourceTwinOverlay.read;exact Twin].
 - intro;apply CachedRelRun.bind_same.
   + destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[|apply CachedPointwise.reflexive].
     apply CachedViewWfChecks.check;[exact Calls|exact(SourceIndexTwin.find a b Twin)|apply SourceTwinOverlay.read;exact Twin].
   + intro;apply CachedRelRun.pure,SourcePushedFrom.push.
Qed.
End CachedTwinNatDefinition.
Print Assumptions CachedTwinNatDefinition.check.
