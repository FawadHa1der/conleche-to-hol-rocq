(** Complete cached head-normalization step and self-tail loop congruence. *)
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedCoreStep CachedCoreLoop
 CachedPointwise CachedViewSpinal CachedViewProjectionReduction.
Unset Implicit Arguments.
Module CachedViewCore.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem scrutinee cheap d e:Same(CachedCoreStep.scrutineeI p cheap d e)(CachedCoreStep.scrutineeI q cheap d e).
Proof. destruct cheap;[exact(core p q Calls true d e)|exact(normal p q Calls d e)]. Qed.
Theorem step mode cheap d e:Same(CachedCoreStep.stepI mode p a cheap d e)(CachedCoreStep.stepI mode q b cheap d e).
Proof.
 destruct e;cbn[CachedCoreStep.stepI];try apply reflexive.
 - apply bind_same;[apply(core p q Calls)|intro v];apply CachedViewSpinal.spine;assumption.
 - apply bind_same;[apply scrutinee|intro c].
   apply bind_same;[apply CachedViewProjectionReduction.reduce;assumption|intro;apply reflexive].
Qed.
Theorem loop budget:forall mode cheap d e,Same(CachedCoreLoop.loopI mode p a cheap d budget e)(CachedCoreLoop.loopI mode q b cheap d budget e).
Proof.
 induction budget as[|budget IH];intros mode cheap d e;[apply reflexive|].
 cbn[CachedCoreLoop.loopI];apply bind_same;[apply step|intros[done|next]];[apply reflexive|apply IH].
Qed.
Theorem body mode cheap d e:Same(CachedCoreLoop.bodyI mode p a cheap d e)(CachedCoreLoop.bodyI mode q b cheap d e).
Proof. apply loop. Qed.
End Reads.
End CachedViewCore.
Print Assumptions CachedViewCore.body.
