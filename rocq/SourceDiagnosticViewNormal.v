(** Exact diagnostic-preserving weak-head loop equality at equal views.
    Recursive callback equality is the induction interface for the knot. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticCore SourceDiagnosticNormalLoop
 SourceDiagnosticPointwise SourceDiagnosticViewReads SourceDiagnosticViewNative.
Import SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewNormal.
Module N:=SourceDiagnosticNormalLoop.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem step d k l:(forall e,Same(k e)(l e))->forall e,Same(N.step p a d k e)(N.step q b d l e).
Proof.
 intros Next e;unfold N.step;apply bind_same;[exact(core p q Calls false d e)|intro head].
 apply bind_same;[apply SourceDiagnosticViewNative.reduce;assumption|intros[value|]];[apply Next|].
 apply bind_same;[apply SourceDiagnosticViewReads.unfold_definition;exact Read|intros[value|]];[apply Next|apply reflexive].
Qed.
Theorem loop budget:forall d e,Same(N.loop p a d budget e)(N.loop q b d budget e).
Proof.
 induction budget as[|budget IH];intros d e;[apply reflexive|].
 cbn[N.loop];apply step;intro next;apply IH.
Qed.
Theorem body d e:Same(N.body p a d e)(N.body q b d e).
Proof. apply loop. Qed.
End Calls.
End SourceDiagnosticViewNormal.
Print Assumptions SourceDiagnosticViewNormal.body.
