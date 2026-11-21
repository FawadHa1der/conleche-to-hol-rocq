(** Exact quick-equality results, including decisive Some false and the
    state handed to the fallback only on None. *)
From ConLeche Require Import Syntax CoreLiterals SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticQuick SourceDiagnosticQuick
 SourceDiagnosticPointwise SourceDiagnosticViewLambdaEquality.
Unset Implicit Arguments.
Module SourceDiagnosticViewQuick.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem pi d A1 B1 A2 B2:Same(SourceDiagnosticQuick.piI p d A1 B1 A2 B2)(SourceDiagnosticQuick.piI q d A1 B1 A2 B2).
Proof. unfold SourceDiagnosticQuick.piI;apply SourceDiagnosticViewLambdaEquality.opened;[exact Calls|intros;apply(equal p q Calls)]. Qed.
Theorem quick mode d a b:Same(SourceDiagnosticQuick.quickI mode p d a b)(SourceDiagnosticQuick.quickI mode q d a b).
Proof.
 unfold SourceDiagnosticQuick.quickI;destruct(CoreLiterals.eqExpr a b);[apply reflexive|].
 destruct a,b;try apply reflexive.
 - apply bind_same;[apply SourceDiagnosticViewLambdaEquality.lambdas;exact Calls|intro;apply reflexive].
 - apply bind_same;[apply pi|intro;apply reflexive].
Qed.
Theorem fallback mode d a b next next':Same next next'->
 Same(SourceDiagnosticQuick.runI mode p d a b next)(SourceDiagnosticQuick.runI mode q d a b next').
Proof.
 intro Next;unfold SourceDiagnosticQuick.runI;apply bind_same;[apply quick|intros[v|]];[apply reflexive|exact Next].
Qed.
End Calls.
End SourceDiagnosticViewQuick.
Print Assumptions SourceDiagnosticViewQuick.quick.
Print Assumptions SourceDiagnosticViewQuick.fallback.
