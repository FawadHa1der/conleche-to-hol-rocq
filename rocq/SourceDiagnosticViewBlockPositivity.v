(** Complete actual block positivity congruence: constructed contexts,
    nested traversal, normalized constructors and checked sort results. *)
From ConLeche Require Import Syntax SourceDiagnosticViewNestData SourceIndex SourceNestContextTwin
 SourceDiagnosticPositivity SourceDiagnosticPointwise SourceDiagnosticRelEquality SourceDiagnosticViewBlockOps
 SourceDiagnosticViewNestContext SourceDiagnosticViewNestRoot SourceDiagnosticViewAbsSorts.
Unset Implicit Arguments.
Module SourceDiagnosticViewBlockPositivity.
Theorem check p q a b f g shape cvs css:
 SourceDiagnosticViewBlockOps.Equal p q->(forall n,f n=g n)->
 SourceDiagnosticPointwise.Same(SourceDiagnosticPositivity.checkBlockPositivity p a f shape cvs css)
 (SourceDiagnosticPositivity.checkBlockPositivity q b g shape cvs css).
Proof.
 intros Ops Read;unfold SourceDiagnosticPositivity.checkBlockPositivity.
 apply(SourceDiagnosticRelEquality.bind _ _ SourceDiagnosticViewNestContext.Related);[apply SourceDiagnosticViewNestContext.block;exact Read|].
 intros[ctxA holesA][ctxB holesB][Ctx Same];cbn[fst snd]in *;subst holesB.
 unfold SourceDiagnosticPositivity.nestUniform;rewrite(SourceDiagnosticViewNestData.uniform ctxA ctxB Ctx).
 apply SourceDiagnosticPointwise.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
 apply SourceDiagnosticPointwise.bind_same;[apply SourceDiagnosticViewNestRoot.root;assumption|intro].
 apply SourceDiagnosticPointwise.bind_same;[apply SourceDiagnosticViewAbsSorts.all;assumption|intro;apply SourceDiagnosticPointwise.reflexive].
Qed.
End SourceDiagnosticViewBlockPositivity.
Print Assumptions SourceDiagnosticViewBlockPositivity.check.
