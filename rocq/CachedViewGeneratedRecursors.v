(** The complete actual generated-recursion stage commutes with twins.
    Shared and rule-overlay callbacks are supplied by the proved cached
    knot; both explicit flushes and every generated rule are preserved. *)
From ConLeche Require Import Syntax SourceIndex SourceIndexTwin SourceTwinOverlay CachedBlockRecCheck
 CachedPointwise CachedViewBlockOps CachedViewClassComparison CachedViewClassFields
 CachedViewClassReads CachedViewRecursorTypes CachedViewGeneratedRules.
Unset Implicit Arguments.
Module CachedViewGeneratedRecursors.
Import CachedBlockRecCheck CachedPointwise.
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
 Same(genRecCheck(shadow mode fuel)a shape nested params tbl rd ms cvs block)
 (genRecCheck(shadow mode fuel)b shape nested params tbl rd ms cvs block).
Proof.
 pose proof(SourceIndexTwin.find a b Twin)as Read.
 pose proof(CachedViewBlockOps.shared mode fuel a b Read(SourceIndexTwin.table a b Twin))as Ops.
 unfold genRecCheck;cbn[shadow opsAt opsRuleR ruleEnv flush].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply CachedViewRecursorTypes.stream;assumption|intro stream].
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply CachedViewClassFields.normals;exact Ops|intro majors].
 apply bind_same;[apply CachedViewClassFields.classes;exact Ops|intro ctors].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply CachedViewClassComparison.map;intro;apply CachedViewClassReads.former;exact Read|intro tys].
 apply bind_same;[apply reflexive|intro pre].
 apply bind_same;[apply CachedViewRecursorTypes.types;assumption|intro gens].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[|intro;apply reflexive].
 apply CachedViewGeneratedRules.recursors.
 - apply CachedViewBlockOps.rule;[apply overlay_read|apply overlay_table].
 - exact Read.
 - apply overlay_read.
Qed.
End Views.
End CachedViewGeneratedRecursors.
Print Assumptions CachedViewGeneratedRecursors.check.
