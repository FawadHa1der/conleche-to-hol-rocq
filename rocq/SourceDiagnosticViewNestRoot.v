(** The actual nested-root and outside-seed loops, with all recursive
    callbacks discharged by the complete finite positivity walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticViewNestData BlockPositivity SourceIndex SourceNestContextTwin SourceNestContextReads
 SourceDiagnosticPositivity SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewNestFields SourceDiagnosticViewNestContainer SourceDiagnosticViewNestPos.
Unset Implicit Arguments.
Module SourceDiagnosticViewNestRoot.
Import BlockPositivity SourceDiagnosticPositivity SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed)(ctxA ctxB:NestCtx).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Hypothesis Ctx:SourceNestContextTwin.Equal ctxA ctxB.
Theorem root holes css:forall st,Same(nestRoot p a ctxA holes css st)(nestRoot q b ctxB holes css st).
Proof.
 induction css as[|cs css IH];intro st;[apply reflexive|].
 cbn[nestRoot];rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx),
 (SourceNestContextTwin.lps ctxA ctxB Ctx),(SourceNestContextTwin.params ctxA ctxB Ctx),
 (SourceNestContextTwin.names ctxA ctxB Ctx).
 apply bind_same.
 - apply SourceDiagnosticViewNestFields.ctors;[exact Ops|exact Ctx|intro;apply SourceDiagnosticViewNestPos.walk;assumption].
 - intro;apply bind_same;[apply IH|intro;apply reflexive].
Qed.
Theorem seeds ks:forall st,Same(nestSeeds p a ctxA ks st)(nestSeeds q b ctxB ks st).
Proof.
 induction ks as[|[key np]ks IH];intro st;[apply reflexive|].
 cbn[nestSeeds];rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx).
 unfold nestInstType;rewrite(SourceDiagnosticViewNestData.instance ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[|intro;apply IH].
 apply SourceDiagnosticViewNestContainer.key;[exact Ops|exact Ctx|apply SourceDiagnosticViewNestPos.walk;assumption].
Qed.
Theorem nested css:Same(nestedBlockPositivity p a ctxA css)(nestedBlockPositivity q b ctxB css).
Proof.
 unfold nestedBlockPositivity;rewrite(SourceNestContextReads.holes ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro holes].
 unfold nestUniform;rewrite(SourceDiagnosticViewNestData.uniform ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply root|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewNestRoot.
Print Assumptions SourceDiagnosticViewNestRoot.root.
Print Assumptions SourceDiagnosticViewNestRoot.seeds.
Print Assumptions SourceDiagnosticViewNestRoot.nested.
