(** Name, level and universe-list constructors preserve every expression
    record and its literal pool readback. Their own constructor may change. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprProtected.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprOtherObserved.
Theorem other_expr_tier c rows m mf t:constructorKind c<>ExprKind->U t<2->
 ConstructorFrame c m mf->ExprTierObserved rows m t->ExprTierObserved rows mf t.
Proof.
 intros Kind Tier Frame Before;constructor.
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=c)(m:=m);[intro E;subst c;apply Kind;reflexivity|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem other_expr_observed c graph m mf:constructorKind c<>ExprKind->ConstructorFrame c m mf->
 ExprObserved graph m->ExprObserved graph mf.
Proof.
 intros Kind Frame[Open[P S]];split.
 - rewrite(protected_open c m mf Frame);exact Open.
 - split;apply other_expr_tier with(c:=c)(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprOtherObserved.
Print Assumptions AguaLArenaExprOtherObserved.other_expr_observed.
