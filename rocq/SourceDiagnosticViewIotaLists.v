(** Exact rich diagnostic list/index comparison congruence used by recursor firing. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticIotaChecks SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewIotaLists.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem list_equal xs:forall d ys,Same(SourceDiagnosticIotaChecks.defEqListI p d xs ys)(SourceDiagnosticIotaChecks.defEqListI q d xs ys).
Proof.
 induction xs as[|x xs IH];intros d ys;destruct ys as[|y ys];try apply reflexive.
 cbn[SourceDiagnosticIotaChecks.defEqListI];apply bind_same;[exact(equal p q Calls d x y)|intros[]];[apply IH|apply reflexive].
Qed.
Theorem index d mI rP cnP ty args idx:Same(SourceDiagnosticIotaChecks.indexI p d mI rP cnP ty args idx)(SourceDiagnosticIotaChecks.indexI q d mI rP cnP ty args idx).
Proof.
 unfold SourceDiagnosticIotaChecks.indexI;destruct(Nat.eqb mI rP);[apply reflexive|].
 apply bind_same;[apply reflexive|intros[e|]];[apply list_equal|apply reflexive].
Qed.
End Calls.
End SourceDiagnosticViewIotaLists.
Print Assumptions SourceDiagnosticViewIotaLists.index.
