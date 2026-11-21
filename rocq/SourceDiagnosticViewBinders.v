(** Exact rich-diagnostic lambda/Pi telescope-loop congruence, including the
    fuel-zero callback handoff and all intermediate memo states. *)
From ConLeche Require Import Syntax SourceDiagnosticCore SourceDiagnosticBinders SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewBinders.
Import SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem sort d e:Same(SourceDiagnosticCore.ensureSort p d e)(SourceDiagnosticCore.ensureSort q d e).
Proof. unfold SourceDiagnosticCore.ensureSort;apply bind_same;[exact(normal p q Calls d e)|intro;apply reflexive]. Qed.
Theorem lambda_leaf d t k fvs stk:Same(SourceDiagnosticBinders.lamsLeafI p d t k fvs stk)(SourceDiagnosticBinders.lamsLeafI q d t k fvs stk).
Proof.
 unfold SourceDiagnosticBinders.lamsLeafI;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer p q Calls(d+k)ob)|intro;apply reflexive].
Qed.
Theorem lambda_loop fuel:forall d t k fvs stk,Same(SourceDiagnosticBinders.lamsI p d fuel t k fvs stk)(SourceDiagnosticBinders.lamsI q d fuel t k fvs stk).
Proof.
 induction fuel as[|fuel IH];intros d t k fvs stk;[apply lambda_leaf|].
 destruct t;cbn[SourceDiagnosticBinders.lamsI];try apply lambda_leaf.
 apply bind_same;[apply reflexive|intro tyo];apply bind_same;[exact(infer p q Calls(d+k)tyo)|intro tty].
 apply bind_same;[apply sort|intro;apply IH].
Qed.
Theorem pi_leaf d t k fvs stk:Same(SourceDiagnosticBinders.pisLeafI p d t k fvs stk)(SourceDiagnosticBinders.pisLeafI q d t k fvs stk).
Proof.
 unfold SourceDiagnosticBinders.pisLeafI;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer p q Calls(d+k)ob)|intro bt].
 apply bind_same;[apply sort|intro;apply reflexive].
Qed.
Theorem pi_loop fuel:forall d t k fvs stk,Same(SourceDiagnosticBinders.pisI p d fuel t k fvs stk)(SourceDiagnosticBinders.pisI q d fuel t k fvs stk).
Proof.
 induction fuel as[|fuel IH];intros d t k fvs stk;[apply pi_leaf|].
 destruct t;cbn[SourceDiagnosticBinders.pisI];try apply pi_leaf.
 apply bind_same;[apply reflexive|intro tyo];apply bind_same;[exact(infer p q Calls(d+k)tyo)|intro tty].
 apply bind_same;[apply sort|intro;apply IH].
Qed.
Theorem lambda peel d ty body:Same(SourceDiagnosticBinders.lambda p peel d ty body)(SourceDiagnosticBinders.lambda q peel d ty body).
Proof.
 unfold SourceDiagnosticBinders.lambda;apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply sort|intro;apply lambda_loop].
Qed.
Theorem pi peel d ty body:Same(SourceDiagnosticBinders.pi p peel d ty body)(SourceDiagnosticBinders.pi q peel d ty body).
Proof.
 unfold SourceDiagnosticBinders.pi;apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply sort|intro;apply pi_loop].
Qed.
End Calls.
End SourceDiagnosticViewBinders.
Print Assumptions SourceDiagnosticViewBinders.lambda.
Print Assumptions SourceDiagnosticViewBinders.pi.
