(** Every integer between the two extremes occurs at the same
    size, left depth, right depth and maximum depth. The size
    needed for the full spread is minimal. *)
From Stdlib Require Import Arith Lia.
From Joint Require Import ShapeBase ShapeAlphaBase ShapeInfer ShapeAlphaSharp
  ShapeAlphaRange ShapeAlphaTwins.

Definition nine := fork (complete 3) (fork leaf leaf).
Definition twenty := fork (complete 4) (fork (complete 2) leaf).
Definition bottom m :=
  match m with
  | 0 => fork (complete 4) nine
  | S p => fork (comb (5+p)) twenty
  end.

Lemma bottom_profile m : m <= 20 ->
  let t := bottom m in forks t = 25+m /\ depth t = 5+m /\ left_depth t = 5+m /\ extra t = 1.
Proof.
  destruct m as [|p];intro bound;[repeat split;reflexivity|].
  change (bottom (S p)) with (fork (comb (5+p)) twenty).
  assert (e : forks twenty = 20 /\ depth twenty = 5) by (split;reflexivity).
  pose proof (size (5+p)). pose proof (left (5+p)).
  pose proof (miss twenty). pose proof (miss (comb (5+p))).
  cbv zeta. cbn [forks depth left_depth extra]. rewrite exact_nodes.
  cbn [forks].
  destruct (Nat.leb_spec (10*S (forks (comb (5+p)) + forks twenty)+9) 256);lia.
Qed.

Lemma grow m p : m <= 20 ->
  let t := extend p (bottom m) in
  forks t = p+(25+m) /\ depth t = p+(5+m) /\ left_depth t = p+(5+m) /\ extra t = p+1.
Proof.
  intro h. induction p as [|p ih];[exact (bottom_profile m h)|].
  cbv zeta in *. cbn [extend]. rewrite ShapeAlphaTwins.lift by lia.
  cbn [forks depth left_depth extra]. lia.
Qed.

Definition sample h i := extend (h-25+i) (bottom (20-i)).

Theorem spectrum h i : 31 <= h -> i <= 20 ->
  let t := sample h i in
  forks t = h+20 /\ depth t = h /\ left_depth t = h /\ right_depth t = 1 /\
  price t 0 = h-21+i.
Proof.
  intros big small. pose proof (grow (20-i) (h-25+i) ltac:(lia)) as data.
  cbv zeta in *. fold (sample h i) in data.
  assert (r : right_depth (sample h i) = 1).
  { unfold sample. destruct (h-25+i) eqn:p;[lia|reflexivity]. }
  rewrite formula. unfold infer_cost. lia.
Qed.

Theorem exact_interval h n : 31 <= h ->
  ((exists t, forks t = h+20 /\ depth t = h /\ left_depth t = h /\ right_depth t = 1 /\
    price t 0 = n) <-> h-21 <= n <= h-1).
Proof.
  intro ge. split.
  - intros (t & sz & d & l & r & cost). pose proof (range t).
    rewrite formula in cost. unfold infer_cost in cost. lia.
  - intro pair. exists (sample h (n-(h-21))).
    pose proof (spectrum h (n-(h-21)) ge ltac:(lia)) as h1. cbv zeta in h1. lia.
Qed.

Theorem minimum t u k : depth t = depth u -> right_depth t = right_depth u ->
  price u k + 20 <= price t k -> depth t + 20 <= forks t.
Proof.
  intros h r spread. rewrite !formula in spread. unfold infer_cost in spread.
  pose proof (range u). pose proof (miss t). lia.
Qed.

Print Assumptions bottom_profile.
Print Assumptions grow.
Print Assumptions spectrum.
Print Assumptions exact_interval.
Print Assumptions minimum.
