(** Two logical expression graphs observed in the same physical arena have
    the same handle views, regardless of unused hash-map representation. *)
From ConLeche Require Import AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension.
Import AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension.
Unset Implicit Arguments.
Module AguaLArenaExprObservedEquivalent.
Theorem observed_expr_views graph graph' m:ExprObserved graph m->ExprObserved graph' m->forall h,exprView graph h=exprView graph' h.
Proof. intros Before After h;rewrite <- (expr_view_readback graph m h Before),<- (expr_view_readback graph' m h After);reflexivity. Qed.
Theorem observed_expr_extend graph graph' m:ExprObserved graph m->ExprObserved graph' m->ExprViewsExtend graph graph'.
Proof. intros Before After h node View;rewrite <-(observed_expr_views graph graph' m Before After h);exact View. Qed.
End AguaLArenaExprObservedEquivalent.
Print Assumptions AguaLArenaExprObservedEquivalent.observed_expr_extend.
