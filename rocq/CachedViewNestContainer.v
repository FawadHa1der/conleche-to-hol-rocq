(** Complete nested-container branch congruence, including active-key
    rejection, group growth, recorded constructors and accepted-key state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceNestContextTwin SourceNestContextReads
 CachedBlockPositivity CachedPointwise CachedViewBlockOps CachedViewNestFields.
Unset Implicit Arguments.
Module CachedViewNestContainer.
Import BlockPositivity CachedBlockPositivity CachedPointwise.
Section Calls.
Variables(p q:CachedBlockOps.CachedBlockOps.Ops)(a b:SourceIndex.Indexed)(ctxA ctxB:NestCtx).
Hypothesis Ops:CachedViewBlockOps.Equal p q.
Hypothesis Ctx:SourceNestContextTwin.Equal ctxA ctxB.
Variables(x y:CachedBlockPositivity.Walk).
Hypothesis Calls:CachedViewNestFields.Walks x y.
Theorem frame prog hi us ds np grp st:
 Same(nestFrame ctxA p a x prog hi us ds np grp st)(nestFrame ctxB q b y prog hi us ds np grp st).
Proof.
 unfold nestFrame;apply bind_same;[apply(CachedViewBlockOps.infer p q Ops)|intro].
 unfold nestGroupCtors;rewrite(SourceNestContextReads.group ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply CachedViewNestFields.ctors;[exact Ops|exact Ctx|intro;exact Calls]|intro;apply reflexive].
Qed.
Theorem fresh prog kb n us ds np cty st:
 Same(nestContNew ctxA p a x prog kb n us ds np cty st)(nestContNew ctxB q b y prog kb n us ds np cty st).
Proof.
 unfold nestContNew;rewrite(SourceNestContextTwin.walk_stack ctxA ctxB Ctx),
 (SourceNestContextTwin.hi ctxA ctxB Ctx),(SourceNestContextTwin.mates ctxA ctxB Ctx).
 unfold nestGrowGroup;rewrite(SourceNestContextReads.grow ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro grp].
 rewrite(SourceNestContextTwin.root_params ctxA ctxB Ctx).
 apply bind_same;[apply frame|intro;apply reflexive].
Qed.
Theorem key prog kb n us ds np cty st:
 Same(nestContKey ctxA p a x prog kb n us ds np cty st)(nestContKey ctxB q b y prog kb n us ds np cty st).
Proof.
 unfold nestContKey;rewrite(SourceNestContextTwin.root_params ctxA ctxB Ctx).
 destruct(List.existsb(keyEq(mkNestKey n us ds))(stateActive st));[apply reflexive|].
 destruct(rootParams ctxB ds &&List.existsb(keyEq(mkNestKey n us ds))(stateKeys st))%bool;[apply reflexive|apply fresh].
Qed.
Theorem container prog kb n us args st:
 Same(nestCont ctxA p a x prog kb n us args st)(nestCont ctxB q b y prog kb n us args st).
Proof.
 unfold nestCont;rewrite(SourceNestContextTwin.container ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro].
 rewrite(SourceNestContextTwin.names ctxA ctxB Ctx),(SourceNestContextTwin.num_params ctxA ctxB Ctx),
 (SourceNestContextTwin.hi ctxA ctxB Ctx).
 do 3(apply bind_same;[apply reflexive|intro]).
 unfold nestInstType;rewrite(SourceNestContextReads.instance ctxA ctxB Ctx).
 apply bind_same;[apply reflexive|intro];apply bind_same;[apply reflexive|intro;apply key].
Qed.
End Calls.
End CachedViewNestContainer.
Print Assumptions CachedViewNestContainer.container.
