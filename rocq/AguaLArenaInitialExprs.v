(** Construct the empty expression graph from actual initialized arena
    storage. Neither row correspondence nor successful readback is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaExprGraphView
 AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaExprPhysicalReadback.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaExprGraphView
 AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaExprPhysicalReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaInitialExprs.
Lemma empty_expr_rows A c make m t:EmptyConstructorStores m->(t=W 0\/t=W 1)->
 ExprRowsObserved A(empty A(handle ExprKind)word)c make m t.
Proof.
 intros Stores Tier;split.
 - pose proof(Stores c unit unit(fun _ _=>false)(fun _ _ _ _=>True)(fun _ _ _=>W 0)(fun _ _ _ _=>True))as Store.
   destruct Store as[_[_[Persistent[Scratch _]]]].
   destruct Tier as[Low|High];subst t;[exact(proj1 Persistent)|exact(proj1 Scratch)].
 - intros i key;cbn[empty nodes];rewrite nth_error_nil;discriminate.
Qed.
Theorem empty_expr_observed m:EmptyConstructorStores m->ExprObserved emptyExprGraph m.
Proof.
 intro Stores;split.
 - pose proof(Stores CBVar unit unit(fun _ _=>false)(fun _ _ _ _=>True)(fun _ _ _=>W 0)(fun _ _ _ _=>True))as Store.
   exact(proj1(proj2 Store)).
 - split;constructor;apply empty_expr_rows;try exact Stores;auto.
Qed.
Theorem empty_arena_expr_view m:EmptyArenaStorage m->forall h,physicalExprView m h=None.
Proof.
 intros[_[Stores _]]h;rewrite(expr_view_readback emptyExprGraph m h(empty_expr_observed m Stores));apply empty_expr_view.
Qed.
End AguaLArenaInitialExprs.
Print Assumptions AguaLArenaInitialExprs.empty_expr_observed.
Print Assumptions AguaLArenaInitialExprs.empty_arena_expr_view.
