(** Concrete readback of every old expression remains unchanged by disjoint
    name/level writes, including physical natural/string literal decoding. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaSchemas AguaLArenaSchema AguaLArenaStoreReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLFrontNonExprFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaSchemas AguaLArenaSchema AguaLArenaStoreReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLFrontNonExprFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNonExprObserved.
Theorem nonexpr_pool_read m final:NonExprFrame m final->forall address,poolRead final address=poolRead m address.
Proof. intros Frame address;unfold poolRead,readWord;rewrite(nonexpr_arrays _ _ Frame)by(left;reflexivity);reflexivity. Qed.
Theorem nonexpr_tier_observed rows m final t:NonExprFrame m final->U t<2->ExprTierObserved rows m t->ExprTierObserved rows final t.
Proof.
 intros Frame Tier Before;constructor;eapply expr_rows_read_frame;try exact Tier;
 try exact(nonexpr_pool_read m final Frame);
 try(apply(nonexpr_store _ _ Frame);left;reflexivity);
 first[exact(expr_bvars rows m t Before)|exact(expr_fvars rows m t Before)|exact(expr_sorts rows m t Before)|
 exact(expr_consts rows m t Before)|exact(expr_apps rows m t Before)|exact(expr_lams rows m t Before)|exact(expr_foralls rows m t Before)|
 exact(expr_lets rows m t Before)|exact(expr_lits rows m t Before)|exact(expr_projs rows m t Before)].
Qed.
Theorem nonexpr_observed graph m final:NonExprFrame m final->ExprObserved graph m->ExprObserved graph final.
Proof.
 intros Frame[Open[P S]];split.
 - rewrite(read_frame_open _ _ _(nonexpr_store _ _ Frame CLit(or_introl eq_refl)));exact Open.
 - split;eapply nonexpr_tier_observed;try exact Frame;try reflexivity;assumption.
Qed.
End AguaLFrontNonExprObserved.
Print Assumptions AguaLFrontNonExprObserved.nonexpr_observed.
