(** Complete exact Pi/lambda opening and telescope equality congruence. *)
From ConLeche Require Import Syntax CoreLiterals SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticQuick SourceDiagnosticQuick
 SourceDiagnosticQuick SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewLambdaEquality.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem opened d next next' A1 B1 A2 B2:(forall x y,Same(next x y)(next' x y))->
 Same(SourceDiagnosticQuick.prefixI p d next A1 B1 A2 B2)(SourceDiagnosticQuick.prefixI q d next' A1 B1 A2 B2).
Proof.
 intro Next;unfold SourceDiagnosticQuick.prefixI;apply bind_same;[exact(equal p q Calls d A1 A2)|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro b1];apply bind_same;[apply reflexive|intro b2;apply Next].
Qed.
Theorem inner mode d b1 b2:Same(SourceDiagnosticQuick.innerI mode p d b1 b2)(SourceDiagnosticQuick.innerI mode q d b1 b2).
Proof.
 unfold SourceDiagnosticQuick.innerI;apply bind_same;[exact(equal p q Calls(S d)b1 b2)|intros[]];[|apply reflexive].
 destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[exact(infer p q Calls(S d)b1)|intro t1].
 apply bind_same;[exact(infer p q Calls(S d)b2)|intro t2;exact(equal p q Calls(S d)t1 t2)].
Qed.
Theorem lambdas fuel:forall mode d A1 B1 A2 B2,
 Same(SourceDiagnosticQuick.lamsI mode p fuel d A1 B1 A2 B2)(SourceDiagnosticQuick.lamsI mode q fuel d A1 B1 A2 B2).
Proof.
 induction fuel as[|fuel IH];intros mode d A1 B1 A2 B2;cbn[SourceDiagnosticQuick.lamsI];apply opened;intros x y.
 - apply inner.
 - destruct x,y;try apply inner.
   destruct(CoreLiterals.eqExpr(ELam x1 x2)(ELam y1 y2));[apply reflexive|apply IH].
Qed.
End Calls.
End SourceDiagnosticViewLambdaEquality.
Print Assumptions SourceDiagnosticViewLambdaEquality.lambdas.
