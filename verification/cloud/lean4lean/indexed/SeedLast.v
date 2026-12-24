(** Separate one operator from the global product estimate.
    An innermost call needs at most its own open alias prefix.
    If no call is visible the expansion length alone suffices. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PrefixMatchAlias BottomView SeedGraph SeedCost SeedMeter SeedInner.
From Joint Require ReferenceWhnf SeedBudget.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma empty_cost env k z p : linked env k z -> inner z=None ->
  steps (cost p z)<=length (expansion z).
Proof.
  induction z as [t|n s T z ih|a z ih] in k,p|-*;intros hit eq;cbn [inner] in eq.
  - apply Nat.le_refl.
  - cbn [cost expansion]. destruct (ReferenceWhnf.opens s);[|apply Nat.le_refl].
    exact (proj1 (Nat.succ_le_mono _ _) (ih 0 false (proj2 hit) eq)).
  - destruct (inner z);discriminate.
Qed.

Lemma named_spent n s T z : ReferenceWhnf.opens s=true ->
  spent (named n s T z)=spent z.
Proof.
  intro yes. unfold spent. cbn [raw_term sites const expansion]. rewrite yes.
  cbn [total]. now rewrite extra.
Qed.

Lemma call_spent a z : spent (call a z)=S (spent z).
Proof. reflexivity. Qed.

Theorem last_cost env k z r p : linked env k z -> inner z=Some r ->
  steps (cost p z)+length env<=
  spent z*length env+length (expansion z)+length (SeedBudget.names r).
Proof.
  induction z as [t|n s T z ih|a z ih] in k,p|-*;intros hit eq;cbn [inner] in eq.
  - discriminate.
  - cbn [cost expansion]. destruct (ReferenceWhnf.opens s) eqn:op;[|discriminate].
    rewrite named_spent by exact op. cbn [enter steps length].
    specialize (ih 0 false (proj2 hit) eq). lia.
  - destruct hit as [ins sub]. rewrite call_spent. cbn [cost expansion]. rewrite Nat.mul_succ_l.
    destruct (inner z) as [b|] eqn:bottom.
    + pose proof (@SeedBudget.budget env p a z (cost true z) ins).
      specialize (ih k true sub eq). lia.
    + injection eq as <-. pose proof (@empty_cost env k z true sub bottom).
      pose proof (@SeedBudget.count env p a z (cost true z) ins). lia.
Qed.

Print Assumptions empty_cost.
Print Assumptions named_spent.
Print Assumptions call_spent.
Print Assumptions last_cost.
