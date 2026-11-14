(** Exact cached lambda/Pi telescope-loop congruence, including the
    fuel-zero callback handoff and all intermediate memo states. *)
From ConLeche Require Import Syntax BlockInstall CachedState CachedCoreCalls CachedBinderInference CachedBinderFront CachedPointwise.
Unset Implicit Arguments.
Module CachedViewBinders.
Import BlockInstallation CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem sort d e:Same(CachedBinderInference.ensureSortI p d e)(CachedBinderInference.ensureSortI q d e).
Proof. unfold CachedBinderInference.ensureSortI;apply bind_same;[exact(normal p q Calls d e)|intro;apply reflexive]. Qed.
Theorem lambda_leaf d t k fvs stk:Same(CachedBinderInference.lamsLeafI p d t k fvs stk)(CachedBinderInference.lamsLeafI q d t k fvs stk).
Proof.
 unfold CachedBinderInference.lamsLeafI;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer p q Calls(d+k)ob)|intro;apply reflexive].
Qed.
Theorem lambda_loop fuel:forall d t k fvs stk,Same(CachedBinderInference.lamsI p d fuel t k fvs stk)(CachedBinderInference.lamsI q d fuel t k fvs stk).
Proof.
 induction fuel as[|fuel IH];intros d t k fvs stk;[apply lambda_leaf|].
 destruct t;cbn[CachedBinderInference.lamsI];try apply lambda_leaf.
 apply bind_same;[apply reflexive|intro tyo];apply bind_same;[exact(infer p q Calls(d+k)tyo)|intro tty].
 apply bind_same;[apply sort|intro;apply IH].
Qed.
Theorem pi_leaf d t k fvs stk:Same(CachedBinderInference.pisLeafI p d t k fvs stk)(CachedBinderInference.pisLeafI q d t k fvs stk).
Proof.
 unfold CachedBinderInference.pisLeafI;apply bind_same;[apply reflexive|intro ob].
 apply bind_same;[exact(infer p q Calls(d+k)ob)|intro bt].
 apply bind_same;[apply sort|intro;apply reflexive].
Qed.
Theorem pi_loop fuel:forall d t k fvs stk,Same(CachedBinderInference.pisI p d fuel t k fvs stk)(CachedBinderInference.pisI q d fuel t k fvs stk).
Proof.
 induction fuel as[|fuel IH];intros d t k fvs stk;[apply pi_leaf|].
 destruct t;cbn[CachedBinderInference.pisI];try apply pi_leaf.
 apply bind_same;[apply reflexive|intro tyo];apply bind_same;[exact(infer p q Calls(d+k)tyo)|intro tty].
 apply bind_same;[apply sort|intro;apply IH].
Qed.
Theorem lambda peel d ty body:Same(CachedBinderFront.lambda p peel d ty body)(CachedBinderFront.lambda q peel d ty body).
Proof.
 unfold CachedBinderFront.lambda;apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply sort|intro;apply lambda_loop].
Qed.
Theorem pi peel d ty body:Same(CachedBinderFront.pi p peel d ty body)(CachedBinderFront.pi q peel d ty body).
Proof.
 unfold CachedBinderFront.pi;apply bind_same;[exact(infer p q Calls d ty)|intro tty].
 apply bind_same;[apply sort|intro;apply pi_loop].
Qed.
End Calls.
End CachedViewBinders.
Print Assumptions CachedViewBinders.lambda.
Print Assumptions CachedViewBinders.pi.
