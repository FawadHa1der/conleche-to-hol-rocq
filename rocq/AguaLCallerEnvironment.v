(** Calling-function metadata and the actual checked stack allowance,
    transported through normal execution and compiler fact contexts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLBceFacts AguaLCompileContext AguaLFunctionTrees AguaLTable AguaLInitialFlow AguaLMinimumFlow
  AguaLPhysicalLayout AguaLStatementPost AguaLCallAllowance.
Import ListNotations AguaLBceFacts AguaLCompileContext AguaLFunctionTrees AguaLTable AguaLInitialFlow AguaLMinimumFlow
  AguaLPhysicalLayout AguaLStatementPost AguaLCallAllowance.
Set Implicit Arguments.
Module AguaLCallerEnvironment.
Record CallerEnvironment G c p l d : Prop := {
  caller_allocation : allocation c=[];
  caller_tier : tierVariable c=None;
  caller_results : functionResults c=resultOf (resultsTable p) (nres (layoutTable G));
  caller_minimum : MinimumTable (layoutTable G) l;
  caller_allowance : CallAllowance G c d
}.
Definition SameCallContext c c' := allocation c'=allocation c /\ tierVariable c'=tierVariable c /\
  functionResults c'=functionResults c /\ stackNeed c'=stackNeed c.
Theorem caller_environment_after G c c' p l l' d u F : SameCallContext c c' -> CallerEnvironment G c p l d ->
  SameSizes l l' -> SPost G F d u -> CallerEnvironment G c' p l' u.
Proof.
  intros [Alloc [Tier [Results Need]]] Before Sizes Post; constructor.
  - rewrite Alloc; exact (caller_allocation Before).
  - rewrite Tier; exact (caller_tier Before).
  - rewrite Results; exact (caller_results Before).
  - eapply minimum_table_sizes; [exact (caller_minimum Before)|exact Sizes].
  - eapply allowance_post; [exact Need|exact Post|exact (caller_allowance Before)].
Qed.
Print Assumptions caller_environment_after.
End AguaLCallerEnvironment.
