(** Exact K, eta and And post-type major-conversion branches. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticRescueCalls SourceDiagnosticMajor
 SourceDiagnosticPointwise SourceDiagnosticViewFabrication CachedViewMajorGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewMajorBranches.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem major_type d major:Same(SourceDiagnosticRescueCalls.typeI p d major)(SourceDiagnosticRescueCalls.typeI q d major).
Proof.
 unfold SourceDiagnosticRescueCalls.typeI;apply bind_same;[exact(infer_io p q Calls d major)|intro tm;exact(normal p q Calls d tm)].
Qed.
Theorem after mode d branch rl cvj cnP T cvT caps major tmaj:
 Same(SourceDiagnosticMajor.afterI mode p a d branch rl cvj cnP T cvT caps major tmaj)
     (SourceDiagnosticMajor.afterI mode q b d branch rl cvj cnP T cvT caps major tmaj).
Proof.
 unfold SourceDiagnosticMajor.afterI;destruct(getAppFn tmaj);try apply reflexive;destruct branch.
 - repeat match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
   try apply reflexive;apply SourceDiagnosticViewFabrication.checked;exact Calls.
 - rewrite(CachedViewMajorGuards.tower a b Table);apply reflexive.
 - rewrite(CachedViewMajorGuards.and_rescue a b Table).
   match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
   [apply SourceDiagnosticViewFabrication.checked;exact Calls|apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewMajorBranches.
Print Assumptions SourceDiagnosticViewMajorBranches.after.
