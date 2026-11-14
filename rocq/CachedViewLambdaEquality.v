(** Complete exact Pi/lambda opening and telescope equality congruence. *)
From ConLeche Require Import Syntax CoreLiterals CachedState CachedCoreCalls CachedOpenedComparison CachedLambdaInner
 CachedLambdaEquality CachedPointwise.
Unset Implicit Arguments.
Module CachedViewLambdaEquality.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem opened d next next' A1 B1 A2 B2:(forall x y,Same(next x y)(next' x y))->
 Same(CachedOpenedComparison.prefixI p d next A1 B1 A2 B2)(CachedOpenedComparison.prefixI q d next' A1 B1 A2 B2).
Proof.
 intro Next;unfold CachedOpenedComparison.prefixI;apply bind_same;[exact(equal p q Calls d A1 A2)|intros[]];[|apply reflexive].
 apply bind_same;[apply reflexive|intro b1];apply bind_same;[apply reflexive|intro b2;apply Next].
Qed.
Theorem inner mode d b1 b2:Same(CachedLambdaInner.innerI mode p d b1 b2)(CachedLambdaInner.innerI mode q d b1 b2).
Proof.
 unfold CachedLambdaInner.innerI;apply bind_same;[exact(equal p q Calls(S d)b1 b2)|intros[]];[|apply reflexive].
 destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[exact(infer p q Calls(S d)b1)|intro t1].
 apply bind_same;[exact(infer p q Calls(S d)b2)|intro t2;exact(equal p q Calls(S d)t1 t2)].
Qed.
Theorem lambdas fuel:forall mode d A1 B1 A2 B2,
 Same(CachedLambdaEquality.lamsI mode p fuel d A1 B1 A2 B2)(CachedLambdaEquality.lamsI mode q fuel d A1 B1 A2 B2).
Proof.
 induction fuel as[|fuel IH];intros mode d A1 B1 A2 B2;cbn[CachedLambdaEquality.lamsI];apply opened;intros x y.
 - apply inner.
 - destruct x,y;try apply inner.
   destruct(CoreLiterals.eqExpr(ELam x1 x2)(ELam y1 y2));[apply reflexive|apply IH].
Qed.
End Calls.
End CachedViewLambdaEquality.
Print Assumptions CachedViewLambdaEquality.lambdas.
