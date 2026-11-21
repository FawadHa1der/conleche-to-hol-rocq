(** Complete rich diagnostic head-normalization step and self-tail loop congruence. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticCoreLoop SourceDiagnosticCoreLoop
 SourceDiagnosticPointwise SourceDiagnosticViewSpinal SourceDiagnosticViewProjectionReduction.
Unset Implicit Arguments.
Module SourceDiagnosticViewCore.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem scrutinee cheap d e:Same(SourceDiagnosticCoreLoop.scrutineeI p cheap d e)(SourceDiagnosticCoreLoop.scrutineeI q cheap d e).
Proof. destruct cheap;[exact(core p q Calls true d e)|exact(normal p q Calls d e)]. Qed.
Theorem step mode cheap d e:Same(SourceDiagnosticCoreLoop.stepI mode p a cheap d e)(SourceDiagnosticCoreLoop.stepI mode q b cheap d e).
Proof.
 destruct e;cbn[SourceDiagnosticCoreLoop.stepI];try apply reflexive.
 - apply bind_same;[apply(core p q Calls)|intro v];apply SourceDiagnosticViewSpinal.spine;assumption.
 - apply bind_same;[apply scrutinee|intro c].
   apply bind_same;[apply SourceDiagnosticViewProjectionReduction.reduce;assumption|intro;apply reflexive].
Qed.
Theorem loop budget:forall mode cheap d e,Same(SourceDiagnosticCoreLoop.loop mode p a cheap d budget e)(SourceDiagnosticCoreLoop.loop mode q b cheap d budget e).
Proof.
 induction budget as[|budget IH];intros mode cheap d e;[apply reflexive|].
 cbn[SourceDiagnosticCoreLoop.loop];apply bind_same;[apply step|intros[done|next]];[apply reflexive|apply IH].
Qed.
Theorem body mode cheap d e:Same(SourceDiagnosticCoreLoop.body mode p a cheap d e)(SourceDiagnosticCoreLoop.body mode q b cheap d e).
Proof. apply loop. Qed.
End Reads.
End SourceDiagnosticViewCore.
Print Assumptions SourceDiagnosticViewCore.body.
