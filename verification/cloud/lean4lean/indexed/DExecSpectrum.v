(** The sharp six-value interval and a twelve-unit height spread
    for genuine dependent leaves. *)
From Stdlib Require Import Arith Lia.
From Joint Require Import ShapeBase DExecLevel DExecAlphaBase DExecInfer
  DExecAlphaSharp DExecAlphaRange.
From Joint Require ShapeAlphaTwins.

Local Abbreviation right_comb := ShapeAlphaTwins.right_comb.
Local Abbreviation complete := ShapeAlphaTwins.complete.
Local Abbreviation extend := ShapeAlphaTwins.extend.

Lemma left n : depth (comb n) = n /\ left_depth (comb n) = n.
Proof. induction n;cbn [comb depth left_depth];lia. Qed.

Theorem opposite n : 14 <= n ->
  depth (comb n) = depth (right_comb n) /\
  price (right_comb n) 0 = price (comb n) 0 + 12.
Proof.
  intro ge. pose proof (left n). pose proof (ShapeAlphaTwins.right n).
  pose proof (range (right_comb n)).
  rewrite !formula,worst. unfold infer_cost,spine.
  destruct n;[lia|]. change (right_depth (comb (S n))) with 1. lia.
Qed.

Lemma lift a b : 9 <= forks a ->
  extra (fork a b) = S (Nat.max (extra a) (extra b)).
Proof.
  intro le. cbn [extra]. rewrite exact_nodes. cbn [forks].
  destruct (Nat.leb_spec (26*S (forks a + forks b)+25) 256);[lia|reflexivity].
Qed.

Definition five := fork (complete 2) (fork leaf leaf).
Definition bottom m :=
  match m with
  | 0 => fork (complete 3) (fork leaf leaf)
  | S p => fork (comb (4+p)) five
  end.

Lemma bottom_profile m : m <= 5 ->
  let t := bottom m in forks t = 9+m /\ depth t = 4+m /\ left_depth t = 4+m /\ extra t = 1.
Proof.
  destruct m as [|p];intro bound;[repeat split;reflexivity|].
  change (bottom (S p)) with (fork (comb (4+p)) five).
  assert (e : forks five = 5 /\ depth five = 3) by (split;reflexivity).
  pose proof (size (4+p)). pose proof (left (4+p)).
  pose proof (miss five). pose proof (miss (comb (4+p))).
  cbv zeta. cbn [forks depth left_depth extra]. rewrite exact_nodes.
  cbn [forks].
  destruct (Nat.leb_spec (26*S (forks (comb (4+p)) + forks five)+25) 256);lia.
Qed.

Lemma grow m p : m <= 5 ->
  let t := extend p (bottom m) in
  forks t = p+(9+m) /\ depth t = p+(4+m) /\ left_depth t = p+(4+m) /\ extra t = p+1.
Proof.
  intro h. induction p as [|p ih];[exact (bottom_profile m h)|].
  cbv zeta in *. cbn [extend]. rewrite lift by lia.
  cbn [forks depth left_depth extra]. lia.
Qed.

Definition sample h i := extend (h-9+i) (bottom (5-i)).

Theorem spectrum h i : 14 <= h -> i <= 5 ->
  let t := sample h i in
  forks t = h+5 /\ depth t = h /\ left_depth t = h /\ right_depth t = 1 /\
  price t 0 = h-5+i.
Proof.
  intros big small. pose proof (grow (5-i) (h-9+i) ltac:(lia)) as data.
  cbv zeta in *. fold (sample h i) in data.
  assert (r : right_depth (sample h i) = 1).
  { unfold sample. destruct (h-9+i) eqn:p;[lia|reflexivity]. }
  rewrite formula. unfold infer_cost,spine. lia.
Qed.

Theorem exact_interval h n : 14 <= h ->
  ((exists t, forks t = h+5 /\ depth t = h /\ left_depth t = h /\ right_depth t = 1 /\
    price t 0 = n) <-> h-5 <= n <= h).
Proof.
  intro ge. split.
  - intros (t & sz & d & l & r & cost). pose proof (range t).
    rewrite formula in cost. unfold infer_cost,spine in cost. lia.
  - intro pair. exists (sample h (n-(h-5))).
    pose proof (spectrum h (n-(h-5)) ge ltac:(lia)) as h1. cbv zeta in h1. lia.
Qed.

Theorem minimum t u k : depth t = depth u -> right_depth t = right_depth u ->
  price u k + 5 <= price t k -> depth t + 5 <= forks t.
Proof.
  intros h r spread. rewrite !formula in spread. unfold infer_cost,spine in spread.
  pose proof (range u). pose proof (miss t). lia.
Qed.

Print Assumptions left.
Print Assumptions opposite.
Print Assumptions lift.
Print Assumptions bottom_profile.
Print Assumptions grow.
Print Assumptions spectrum.
Print Assumptions exact_interval.
Print Assumptions minimum.
