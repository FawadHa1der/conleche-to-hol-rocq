(** Actual abstract-constructor sort validation is pointwise view local,
    with both early list termination and all checked universes preserved. *)
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceNestContextTwin
 CachedBlockPositivity CachedPointwise CachedViewBlockOps CachedViewConstructorChecks.
Unset Implicit Arguments.
Module CachedViewAbsSorts.
Import BlockPositivity CachedBlockPositivity CachedPointwise.
Section Ops.
Variables(p q:CachedBlockOps.CachedBlockOps.Ops)(a b:SourceIndex.Indexed)(ctxA ctxB:NestCtx).
Hypothesis Ops:CachedViewBlockOps.Equal p q.
Hypothesis Ctx:SourceNestContextTwin.Equal ctxA ctxB.
Theorem one cs:forall os,Same(checkAbsCtorSorts p a ctxA cs os)(checkAbsCtorSorts q b ctxB cs os).
Proof.
 induction cs as[|c cs IH];intros[|o os];try apply reflexive.
 cbn[checkAbsCtorSorts];rewrite(SourceNestContextTwin.lps ctxA ctxB Ctx),
 (SourceNestContextTwin.hi ctxA ctxB Ctx),(SourceNestContextTwin.sort ctxA ctxB Ctx).
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply CachedViewConstructorChecks.sorts;exact Ops|intro;apply IH].
Qed.
Theorem all css:forall oss,Same(checkAbsCtorSortsAll p a ctxA css oss)(checkAbsCtorSortsAll q b ctxB css oss).
Proof.
 induction css as[|cs css IH];intros[|os oss];try apply reflexive.
 cbn[checkAbsCtorSortsAll];apply bind_same;[apply one|intro;apply IH].
Qed.
End Ops.
End CachedViewAbsSorts.
Print Assumptions CachedViewAbsSorts.all.
