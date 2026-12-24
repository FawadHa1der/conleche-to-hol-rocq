(** Sharpness examples at every sufficiently large height. Move the
    branching mass from the top of a comb to its deepest leaves. *)
From Stdlib Require Import Arith Lia.
From Joint Require Import ShapeBase ShapeAlphaBase ShapeInfer ShapeAlphaSharp ShapeAlphaRange.

Fixpoint right_comb n :=
  match n with 0 => leaf | S p => fork leaf (right_comb p) end.
Fixpoint complete n :=
  match n with 0 => leaf | S p => fork (complete p) (complete p) end.
Fixpoint extend n t :=
  match n with 0 => t | S p => fork (extend p t) leaf end.

Lemma left n : depth (comb n) = n /\ left_depth (comb n) = n.
Proof. induction n;cbn [comb depth left_depth];lia. Qed.

Lemma right n : depth (right_comb n) = n /\ right_depth (right_comb n) = n.
Proof. induction n;cbn [right_comb depth right_depth];lia. Qed.

Theorem opposite n : 31 <= n ->
  depth (comb n) = depth (right_comb n) /\
  price (right_comb n) 0 = price (comb n) 0 + 26.
Proof.
  intro ge. pose proof (left n). pose proof (right n).
  pose proof (range (right_comb n)).
  rewrite !formula,worst. unfold infer_cost.
  destruct n;[lia|]. change (right_depth (comb (S n))) with 1. lia.
Qed.

Lemma lift a b : 25 <= forks a ->
  extra (fork a b) = S (Nat.max (extra a) (extra b)).
Proof.
  intro le. cbn [extra]. rewrite exact_nodes. cbn [forks].
  destruct (Nat.leb_spec (10*S (forks a + forks b)+9) 256);[lia|reflexivity].
Qed.

Lemma block n :
  let t := extend n (complete 5) in
  forks t = n+31 /\ depth t = n+5 /\ left_depth t = n+5 /\ extra t = n+1.
Proof.
  induction n as [|n ih];[repeat split;reflexivity|].
  cbv zeta in *. cbn [extend]. rewrite lift by lia.
  cbn [forks depth left_depth extra]. lia.
Qed.

Definition high n := extend (S (25+n)) (complete 5).
Definition side := fork (complete 4) (comb 10).
Definition low n := fork (fork (comb (29+n)) side) leaf.

Lemma high_profile n :
  forks (high n) = 57+n /\ depth (high n) = 31+n /\ left_depth (high n) = 31+n /\
  right_depth (high n) = 1 /\ extra (high n) = 27+n.
Proof.
  pose proof (block (S (25+n))) as h. cbv zeta in h. unfold high.
  split;[lia|]. split;[lia|]. split;[lia|]. split;[reflexivity|lia].
Qed.

Lemma low_profile n :
  forks (low n) = 57+n /\ depth (low n) = 31+n /\ left_depth (low n) = 31+n /\
  right_depth (low n) = 1 /\ extra (low n) = 7+n.
Proof.
  assert (s : forks side = 26) by reflexivity.
  pose proof (paths side). pose proof (miss side).
  pose proof (size (29+n)). pose proof (left (29+n)).
  unfold low. split;[cbn [forks];lia|].
  split;[cbn [depth];lia|]. split;[cbn [left_depth];lia|].
  split;[reflexivity|].
  rewrite !lift by (cbn [forks];lia). rewrite worst. cbn [extra]. lia.
Qed.

Theorem twins n :
  forks (low n) = forks (high n) /\
  depth (low n) = depth (high n) /\
  left_depth (low n) = left_depth (high n) /\
  right_depth (low n) = right_depth (high n) /\
  price (low n) 0 = 10+n /\ price (high n) 0 = 30+n.
Proof.
  pose proof (low_profile n). pose proof (high_profile n).
  rewrite !formula. unfold infer_cost. lia.
Qed.

Print Assumptions left.
Print Assumptions right.
Print Assumptions opposite.
Print Assumptions lift.
Print Assumptions block.
Print Assumptions high_profile.
Print Assumptions low_profile.
Print Assumptions twins.
