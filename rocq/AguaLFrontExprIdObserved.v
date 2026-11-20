(** Actual expression ID-table footprints preserve the complete expression
    arena representation and its concrete physical handle readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprReadFrame AguaLFrontExprIdFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprReadFrame AguaLFrontExprIdFrame.
Unset Implicit Arguments.
Module AguaLFrontExprIdObserved.
Theorem expr_id_pool_read m mf:FrontExprIdFrame m mf->forall address,poolRead mf address=poolRead m address.
Proof.
 intros Frame address;unfold poolRead,readWord.
 rewrite(front_expr_id_arrays m mf Frame (tierA 0(poolTier address)));[reflexivity| |].
 - unfold FrontExprIdArray;cbn[arr tierA In];intuition discriminate.
 - intro Same;apply(f_equal arr)in Same;discriminate.
Qed.
Theorem expr_id_observed graph m mf:FrontExprIdFrame m mf->ExprObserved graph m->ExprObserved graph mf.
Proof.
 intros Frame Observed;apply expr_observed_read_frame with(m:=m).
 - intro c;apply front_expr_id_store_frame;exact Frame.
 - apply expr_id_pool_read;exact Frame.
 - exact Observed.
Qed.
Theorem expr_id_view graph m mf:FrontExprIdFrame m mf->ExprObserved graph m->
 forall h,physicalExprView mf h=physicalExprView m h.
Proof.
 intros Frame Observed h;rewrite(expr_view_readback graph m h Observed),
 (expr_view_readback graph mf h(expr_id_observed graph m mf Frame Observed));reflexivity.
Qed.
End AguaLFrontExprIdObserved.
Print Assumptions AguaLFrontExprIdObserved.expr_id_view.
