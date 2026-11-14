(** Complete actual block positivity congruence: constructed contexts,
    nested traversal, normalized constructors and checked sort results. *)
From ConLeche Require Import Syntax SourceIndex SourceNestContextTwin
 CachedBlockPositivity CachedPointwise CachedRelEquality CachedViewBlockOps
 CachedViewNestContext CachedViewNestRoot CachedViewAbsSorts.
Unset Implicit Arguments.
Module CachedViewBlockPositivity.
Theorem check p q a b f g shape cvs css:
 CachedViewBlockOps.Equal p q->(forall n,f n=g n)->
 CachedPointwise.Same(CachedBlockPositivity.checkBlockPositivity p a f shape cvs css)
 (CachedBlockPositivity.checkBlockPositivity q b g shape cvs css).
Proof.
 intros Ops Read;unfold CachedBlockPositivity.checkBlockPositivity.
 apply(CachedRelEquality.bind _ _ CachedViewNestContext.Related);[apply CachedViewNestContext.block;exact Read|].
 intros[ctxA holesA][ctxB holesB][Ctx Same];cbn[fst snd]in *;subst holesB.
 unfold CachedBlockPositivity.nestUniform;rewrite(SourceNestContextTwin.uniform ctxA ctxB Ctx).
 apply CachedPointwise.bind_same;[apply CachedPointwise.reflexive|intro].
 apply CachedPointwise.bind_same;[apply CachedViewNestRoot.root;assumption|intro].
 apply CachedPointwise.bind_same;[apply CachedViewAbsSorts.all;assumption|intro;apply CachedPointwise.reflexive].
Qed.
End CachedViewBlockPositivity.
Print Assumptions CachedViewBlockPositivity.check.
