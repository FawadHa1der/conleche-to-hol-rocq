(** A call-free function whose locals already cover its syntax is unchanged
    by inlining. This avoids normalizing repeated ROM literals merely to
    compare identical function bodies; all conditions remain kernel-checked. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLAllocationUses AguaLInlineBounds AguaLInlinePass.
Import AguaL AguaLAllocationUses AguaLInlineBounds AguaLInlinePass.
Set Implicit Arguments.
Module AguaLInlineLeafIdentity.
Theorem inline_stmt_leaf env offset c : stmtCalls c=false -> inlineStmt env offset c=c.
Proof.
  induction c; cbn [stmtCalls inlineStmt]; intro Leaf; try reflexivity; try discriminate;
    try (apply orb_false_iff in Leaf as [A B]; rewrite (IHc1 A),(IHc2 B); reflexivity).
  rewrite (IHc Leaf); reflexivity.
Qed.
Theorem inline_region_leaf env c : stmtCalls c=false -> regionSize env c=0%nat.
Proof.
  induction c; cbn [stmtCalls regionSize]; intro Leaf; try reflexivity; try discriminate;
    try (apply orb_false_iff in Leaf as [A B]; rewrite (IHc1 A),(IHc2 B); reflexivity).
  apply IHc,Leaf.
Qed.
Theorem inline_function_leaf env fd : stmtCalls (body fd)=false -> (stmtBound (body fd)<=nlocals fd)%nat ->
  inlineFunction env fd=fd.
Proof.
  intros Leaf Bound; assert (Same:enlargedFunction env fd=fd).
  { unfold enlargedFunction; rewrite Nat.max_l by exact Bound.
    rewrite inline_region_leaf by exact Leaf; rewrite Nat.add_0_r,inline_stmt_leaf by exact Leaf.
    destruct fd; reflexivity. }
  unfold inlineFunction; rewrite Same; destruct (_ <? _)%nat; reflexivity.
Qed.
Corollary inline_function_leaf_checked env fd : stmtCalls (body fd)=false ->
  (stmtBound (body fd)<=?nlocals fd)%nat=true -> inlineFunction env fd=fd.
Proof. intros Leaf Bound; apply inline_function_leaf; [exact Leaf|apply Nat.leb_le,Bound]. Qed.
Print Assumptions inline_function_leaf_checked.
End AguaLInlineLeafIdentity.
