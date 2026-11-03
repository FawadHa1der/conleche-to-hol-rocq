(** Bounds and ABI side conditions derived from the exact tier-selection
    computation, plus the allocation fallback for stack-passed arguments. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLCompileContext AguaLAllocationUses AguaLFunctionAllocation.
Import ListNotations AguaLCompileContext AguaLAllocationUses AguaLFunctionAllocation.
Set Implicit Arguments.
Module AguaLFunctionTierFacts.
Lemma bestTier_bound uses i best n : i<=n -> (forall x,best=Some x -> x<n) ->
  forall x,bestTier uses i best=Some x -> x<n.
Proof.
  revert best; induction i as [|i IH]; intros best Bound Prev x E; [apply Prev; exact E|].
  cbn [bestTier] in E; eapply IH; [lia| |exact E].
  intros y Y; destruct (betterTier uses i best); [inversion Y; lia|apply Prev; exact Y].
Qed.
Theorem tier_parameter fd x : tierOf fd=Some x ->
  x<AguaL.nparams fd /\ AguaL.nparams fd<length argRegs /\ AguaL.nparams fd<=AguaL.nlocals fd.
Proof.
  unfold tierOf; destruct (stmtCalls (AguaL.body fd) || (length argRegs<=?AguaL.nparams fd) ||
    (AguaL.nlocals fd<?AguaL.nparams fd)) eqn:Guard; [discriminate|]. intro E.
  apply orb_false_iff in Guard; destruct Guard as [Guard Size]; apply orb_false_iff in Guard; destruct Guard as [Calls Params].
  apply Nat.leb_gt in Params; apply Nat.ltb_ge in Size; split; [|auto].
  eapply (@bestTier_bound _ (AguaL.nparams fd) None (AguaL.nparams fd)); [reflexivity|intros y No; discriminate|exact E].
Qed.
Theorem stack_params_allocation fd : length argRegs<AguaL.nparams fd -> functionAllocation fd=[].
Proof.
  intro Many; assert (Leaf: leafAllocation fd=[]).
  { unfold leafAllocation; assert (Guard: (length argRegs<?AguaL.nparams fd)=true) by (apply Nat.ltb_lt; exact Many).
    rewrite Guard,orb_true_r; reflexivity. }
  unfold functionAllocation; rewrite Leaf; destruct (negb (stmtCalls (AguaL.body fd)) &&
    allocOk (AguaL.nparams fd) [] && tierFree (tierOf fd) []); reflexivity.
Qed.
Theorem stack_params_tier fd : length argRegs<=AguaL.nparams fd -> tierOf fd=None.
Proof.
  intro Many; unfold tierOf; assert (Guard: (length argRegs<=?AguaL.nparams fd)=true) by (apply Nat.leb_le; exact Many).
  rewrite Guard,orb_true_r; reflexivity.
Qed.
Print Assumptions tier_parameter.
End AguaLFunctionTierFacts.
