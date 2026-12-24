(** Fixing the maximum depth leaves at most twelve fuel units
    undecided. Fixing the right depth as well reduces this to five. *)
From Stdlib Require Import Arith Lia.
From Joint Require Import ShapeBase DLeafBase DExecLevel DExecAlphaBase DExecInfer DExecAlphaSharp.

Lemma paths t : right_depth t <= depth t /\ depth t <= forks t.
Proof. induction t;cbn [right_depth depth forks];lia. Qed.

Lemma capacity t : S (forks t) <= 2 ^ depth t.
Proof.
  induction t as [|a ia b ib];[reflexivity|].
  cbn [forks depth Nat.pow].
  pose proof (Nat.pow_le_mono_r 2 (depth a) (Nat.max (depth a) (depth b))
    ltac:(lia) ltac:(lia)).
  pose proof (Nat.pow_le_mono_r 2 (depth b) (Nat.max (depth a) (depth b))
    ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma shallow t : 256 < nodes t -> 4 <= depth t.
Proof.
  rewrite exact_nodes. intro big. pose proof (capacity t).
  destruct (le_lt_dec 4 (depth t));[assumption|].
  pose proof (Nat.pow_le_mono_r 2 (depth t) 3 ltac:(lia) ltac:(lia)) as bound. change (2^3) with 8 in bound. lia.
Qed.

Theorem range t : depth t - 8 <= extra t <= depth t - 3.
Proof.
  induction t as [|a ia b ib];[now split|].
  cbn [extra]. destruct (Nat.leb_spec (nodes (fork a b)) 256) as [ok|large].
  - rewrite exact_nodes in ok. pose proof (paths (fork a b)). lia.
  - pose proof (shallow _ large). cbn [depth] in *. lia.
Qed.

Lemma formula t k : price t k = Nat.max (infer_cost t k) (3 + extra t).
Proof.
  unfold price. cbn [extra].
  destruct (Nat.leb_spec (nodes (fork t t)) 256) as [ok|large];[|lia].
  rewrite exact_nodes in ok. cbn [forks] in ok.
  pose proof (miss t). unfold infer_cost,spine. lia.
Qed.

Theorem spread_height t u k : depth t = depth u -> price t k <= price u k + 12.
Proof.
  intro h. rewrite !formula. unfold infer_cost,spine.
  pose proof (range t). pose proof (range u). pose proof (paths t). lia.
Qed.

Theorem spread t u k : depth t = depth u -> right_depth t = right_depth u ->
  price t k <= price u k + 5.
Proof.
  intros h r. rewrite !formula. unfold infer_cost,spine.
  pose proof (range t). pose proof (range u). lia.
Qed.

Print Assumptions paths.
Print Assumptions capacity.
Print Assumptions shallow.
Print Assumptions range.
Print Assumptions formula.
Print Assumptions spread_height.
Print Assumptions spread.
