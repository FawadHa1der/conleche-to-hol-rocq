(** Exact prepared-major recursor dispatch, stored RHS reads and application. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticFire SourceDiagnosticPointwise SourceDiagnosticViewReads SourceDiagnosticViewFire.
Unset Implicit Arguments.
Module SourceDiagnosticViewIotaPrepared.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem prepared mode d c cv mI rP rules us args major:
 Same(SourceDiagnosticFire.preparedI mode p a d c cv mI rP rules us args major)
     (SourceDiagnosticFire.preparedI mode q b d c cv mI rP rules us args major).
Proof.
 unfold SourceDiagnosticFire.preparedI;destruct(getAppFn major);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|];[|apply reflexive].
 destruct(Nat.eqb(length(getAppArgs major))(rr_ctorParams rl+rr_nfields rl));[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewFire.fire;assumption|intros[]];[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewReads.rules;exact Read|intro;apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewIotaPrepared.
Print Assumptions SourceDiagnosticViewIotaPrepared.prepared.
