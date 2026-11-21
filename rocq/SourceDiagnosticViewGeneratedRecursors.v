(** The complete actual generated-recursion stage commutes with twins.
    Shared and rule-overlay callbacks are supplied by the proved cached
    knot; both explicit flushes and every generated rule are preserved. *)
From ConLeche Require Import Syntax CachedBlockRecCheck SourceIndex SourceIndexTwin SourceTwinOverlay SourceDiagnosticGeneration
 SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewClassComparison SourceDiagnosticViewClassFields
 SourceDiagnosticViewClassReads SourceDiagnosticViewRecursorTypes SourceDiagnosticViewGeneratedRules.
Unset Implicit Arguments.
Module SourceDiagnosticViewGeneratedRecursors.
Import CachedBlockRecCheck SourceDiagnosticGeneration SourceDiagnosticPointwise.
Section Views.
Variables(a b:SourceIndex.Indexed).
Hypothesis Twin:SourceIndexTwin.Twin a b.
Theorem overlay_read shape ms cvs cls:forall n,
 SourceIndex.find(classFeROvl shape ms cvs cls a)n=SourceIndex.find(classFeROvl shape ms cvs cls b)n.
Proof. unfold classFeROvl;apply SourceTwinOverlay.read;exact Twin. Qed.
Theorem overlay_table shape ms cvs cls:forall n,
 SourceIndex.findTable(classFeROvl shape ms cvs cls a)n=SourceIndex.findTable(classFeROvl shape ms cvs cls b)n.
Proof. unfold classFeROvl;apply SourceTwinOverlay.table;exact Twin. Qed.
Theorem check mode fuel shape nested params tbl rd ms cvs block:
 Same(genRecCheck mode fuel a shape nested params tbl rd ms cvs block)
 (genRecCheck mode fuel b shape nested params tbl rd ms cvs block).
Proof.
 pose proof(SourceIndexTwin.find a b Twin)as Read.
 pose proof(SourceDiagnosticViewBlockOps.shared mode fuel a b Read(SourceIndexTwin.table a b Twin))as Ops.
 unfold genRecCheck.
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply SourceDiagnosticViewRecursorTypes.stream;assumption|intro stream].
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply SourceDiagnosticViewClassFields.normals;exact Ops|intro majors].
 apply bind_same;[apply SourceDiagnosticViewClassFields.classes;exact Ops|intro ctors].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply SourceDiagnosticViewClassComparison.map;intro;apply SourceDiagnosticViewClassReads.former;exact Read|intro tys].
 apply bind_same;[apply reflexive|intro pre].
 apply bind_same;[apply SourceDiagnosticViewRecursorTypes.types;assumption|intro gens].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[|intro;apply reflexive].
 apply SourceDiagnosticViewGeneratedRules.recursors.
 - apply SourceDiagnosticViewBlockOps.rule;[apply overlay_read|apply overlay_table].
 - exact Read.
 - apply overlay_read.
Qed.
End Views.
End SourceDiagnosticViewGeneratedRecursors.
Print Assumptions SourceDiagnosticViewGeneratedRecursors.check.
