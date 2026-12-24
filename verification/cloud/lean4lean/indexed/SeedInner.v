(** Isolate the innermost operator on the open expansion path.
    Each enclosing call may use the whole visible table. Keep the
    actual alias count for the last one. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PrefixMatchAlias BottomView SeedGraph SeedCost SeedMeter.
From Joint Require ReferenceWhnf SeedBudget.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint inner z : option operator :=
  match z with
  | seed _=>None
  | named _ s _ u=>if ReferenceWhnf.opens s then inner u else None
  | call r u=>match inner u with Some t=>Some t | None=>Some r end
  end.

Lemma last_hit env k z r : linked env k z -> inner z=Some r -> installed env r.
Proof.
  induction z as [t|n s T z ih|a z ih] in k|-*;intros hit eq;cbn [inner] in eq.
  - discriminate.
  - destruct (ReferenceWhnf.opens s);[exact (ih 0 (proj2 hit) eq)|discriminate].
  - destruct (inner z) as [b|];[exact (ih k (proj2 hit) eq)|].
    injection eq as <-. exact (proj1 hit).
Qed.

Print Assumptions last_hit.
