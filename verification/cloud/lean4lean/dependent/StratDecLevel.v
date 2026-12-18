(** The existing all-name level decision specializes to arbitrary
    LeanPort parameters, without a bound on the largest index. *)
From LeanPort Require Import SemanticModel.
From Joint Require Import UniverseBridge EveryName.

Definition strat_levelb (u v : VLevel) : bool :=
  match EveryName.decide (UniverseBridge.con u) (UniverseBridge.con v) with
  | LP.Accept true => true
  | _ => false
  end.

Theorem strat_levelb_iff u v :
  strat_levelb u v = true <-> vlevel_equiv u v.
Proof.
  unfold strat_levelb. rewrite <- UniverseBridge.semantics_iff, <- EveryName.decision_exact.
  destruct (EveryName.decision_total (UniverseBridge.con u) (UniverseBridge.con v))
    as [[|] ->]; split; intro h; try discriminate; reflexivity.
Qed.

Definition strat_level_dec u v : {vlevel_equiv u v} + {~ vlevel_equiv u v}.
Proof.
  destruct (strat_levelb u v) eqn:e.
  - left. exact (proj1 (strat_levelb_iff u v) e).
  - right. intro h. rewrite (proj2 (strat_levelb_iff u v) h) in e. discriminate.
Defined.

Print Assumptions strat_levelb_iff.
Print Assumptions strat_level_dec.
