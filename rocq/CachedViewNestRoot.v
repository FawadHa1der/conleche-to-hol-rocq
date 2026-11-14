(** The actual nested-root and outside-seed loops, with all recursive
    callbacks discharged by the complete finite positivity walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceNestContextTwin SourceNestContextReads
 CachedBlockPositivity CachedPointwise CachedViewBlockOps CachedViewNestFields CachedViewNestContainer CachedViewNestPos.
Unset Implicit Arguments.
Module CachedViewNestRoot.
Import BlockPositivity CachedBlockPositivity CachedPointwise.
Section Ops.
Variables(p q:CachedBlockOps.CachedBlockOps.Ops)(a b:SourceIndex.Indexed)(ctxA ctxB:NestCtx).
Hypothesis Ops:CachedViewBlockOps.Equal p q.
Hypothesis Ctx:SourceNestContextTwin.Equal ctxA ctxB.
Theorem root holes css:forall st,Same(nestRoot p a ctxA holes css st)(nestRoot q b ctxB holes css st).
Proof.
 induction css as[|cs css IH];intro st;[apply reflexive|].
 cbn[nestRoot];rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx),
 (SourceNestContextTwin.lps ctxA ctxB Ctx),(SourceNestContextTwin.params ctxA ctxB Ctx),
 (SourceNestContextTwin.names ctxA ctxB Ctx).
 apply bind_same.
 - apply CachedViewNestFields.ctors;[exact Ops|exact Ctx|intro;apply CachedViewNestPos.walk;assumption].
 - intro;apply bind_same;[apply IH|intro;apply reflexive].
Qed.
Theorem seeds ks:forall st,Same(nestSeeds p a ctxA ks st)(nestSeeds q b ctxB ks st).
Proof.
 induction ks as[|[key np]ks IH];intro st;[apply reflexive|].
 cbn[nestSeeds];rewrite(SourceNestContextTwin.hi ctxA ctxB Ctx).
 unfold nestInstType;rewrite(SourceNestContextReads.instance ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[|intro;apply IH].
 apply CachedViewNestContainer.key;[exact Ops|exact Ctx|apply CachedViewNestPos.walk;assumption].
Qed.
Theorem nested css:Same(nestedBlockPositivity p a ctxA css)(nestedBlockPositivity q b ctxB css).
Proof.
 unfold nestedBlockPositivity;rewrite(SourceNestContextReads.holes ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro holes].
 unfold nestUniform;rewrite(SourceNestContextTwin.uniform ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply root|intro;apply reflexive].
Qed.
End Ops.
End CachedViewNestRoot.
Print Assumptions CachedViewNestRoot.root.
Print Assumptions CachedViewNestRoot.seeds.
Print Assumptions CachedViewNestRoot.nested.
