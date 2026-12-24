(** The two sides of a transparent comparison can move in lockstep.
    Public defeq has no shortcut for a one-step definitional neighbour
    when the chosen policy also moves the neighbour. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy.
From Joint Require Import CrossBase LazyCompare LazyHints.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition rounds (graded:bool) i := if graded then 2 else S (S i).
Definition depth graded i := Nat.max 4 (rounds graded i).
Definition rec_at graded n k := inference_only (checker (S k) (ladder graded n) []).
Definition run graded n k g r t s :=
  core_lazy_delta r (rec_at graded n k) (S k) (ladder graded n) [] g t s.

Lemma done graded n k g r i :
  run graded n k g r (value i) (value i) =
    if 1 <=? r then Accept (ConversionDone true) else Decline OutOfFuel.
Proof.
  destruct r;[reflexivity|]. unfold run. cbn [core_lazy_delta].
  unfold core_quick. now rewrite reflexive.
Qed.

Lemma change_heads graded n k g r i : i < n ->
  run graded n k g (S r) (value (S i)) (value i) =
  run graded n k g r (value i) (value (if graded then i else Nat.pred i)).
Proof.
  intro lt. unfold run,rec_at.
  apply LazyCompare.next;[apply stale|reflexivity|apply safe|apply step];exact lt.
Qed.

Theorem exact_rounds graded n k g r i : i < n ->
  run graded n k g r (value (S i)) (value i) =
    if rounds graded i <=? r then Accept (ConversionDone true) else Decline OutOfFuel.
Proof.
  revert r. induction i;intros [|r] h;try (destruct graded;reflexivity).
  - rewrite change_heads by exact h. destruct graded;apply done.
  - rewrite change_heads by exact h. destruct graded;[apply done|].
    rewrite IHi by lia. reflexivity.
Qed.

Lemma proof_test graded n k g i : i < n ->
  core_proof_irrel (rec_at graded n k) (S k) g (value (S i)) (value i) =
    if 2 <=? k then Accept None else Decline OutOfFuel.
Proof.
  intro lt. unfold core_proof_irrel.
  assert (left : infer_method (rec_at graded n k) g (value (S i)) = Accept target).
  { change (infer_step (checker k (ladder graded n) []) k (ladder graded n) []
          false g (value (S i)) = Accept target).
    cbn [value infer_step]. now rewrite get by exact lt. }
  rewrite left. destruct k as [|[|k]];reflexivity.
Qed.

Lemma supported graded n i : core_supported (ladder graded n) (value i) = true.
Proof. destruct i;reflexivity. Qed.

Theorem compare graded n g i f : i < n ->
  defeq f (ladder graded n) [] g (value (S i)) (value i) =
    if depth graded i <=? f then Accept true else Decline OutOfFuel.
Proof.
  intro lt. destruct f as [|[|k]];[destruct graded,i;reflexivity| |].
  { unfold defeq. rewrite !supported. cbn [andb]. rewrite head_step_eq.
    unfold defeq_step,core_quick. rewrite stale. destruct graded,i;reflexivity. }
  unfold defeq. rewrite !supported. cbn [andb]. rewrite head_step_eq.
  unfold defeq_step. cbv zeta. fold (rec_at graded n k).
  rewrite (bypass _ _ _ (stale i) (eq_refl : (candidate (value (S i)) || candidate (value i)) = true)).
  assert (tr : core_true_shortcut (rec_at graded n k) (ladder graded n) g
                 (value (S i)) (value i) = Accept false) by (destruct i;reflexivity).
  cbn [Syntax.bind]. rewrite tr. cbn [Syntax.bind]. rewrite proof_test by exact lt.
  unfold depth. destruct (Nat.leb_spec 2 k).
  - cbn [Syntax.bind]. unfold rec_at. rewrite !cheap by lia. cbn [Syntax.bind].
    pose proof (@exact_rounds graded n k g (S (S k)) i lt) as eq.
    unfold run,rec_at in eq. rewrite eq.
    destruct (Nat.leb_spec (rounds graded i) (S (S k))),
      (Nat.leb_spec (Nat.max 4 (rounds graded i)) (S (S k)));try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max 4 (rounds graded i)) (S (S k)));[lia|reflexivity].
Qed.


Lemma typed graded n f i g : i <= n ->
  infer (S f) (ladder graded n) [] g (value i) = Accept target.
Proof.
  intro le. destruct i;[reflexivity|]. rewrite infer_step_eq.
  cbn [infer_step value]. now rewrite get by lia.
Qed.

Theorem checked graded n g i f : i < n ->
  check_defeq f (ladder graded n) [] g (value (S i)) (value i) =
    if depth graded i <=? f then Accept tt else Decline OutOfFuel.
Proof.
  intro h. destruct f;[destruct graded,i;reflexivity|].
  unfold check_defeq. rewrite !typed by lia. cbn [Syntax.bind].
  assert (same : defeq (S f) (ladder graded n) [] g target target = Accept true)
    by reflexivity.
  rewrite same,compare by exact h. now destruct (depth graded i <=? S f).
Qed.

Lemma enough graded n g i k r : i < n -> rounds graded i <= r ->
  follow (rec_at graded n k) (S k) (ladder graded n) [] g r (value (S i)) (value i) = true.
Proof.
  assert (same : forall j f, 1 <= f ->
    follow (rec_at graded n k) (S k) (ladder graded n) [] g f (value j) (value j) = true).
  { intros j [|f] le;[lia|]. cbn [follow]. now rewrite reflexive. }
  revert r. induction i;intros [|r] lt le;unfold rounds in le;try (destruct graded;lia).
  all: cbn [follow];rewrite stale;unfold rec_at;
    rewrite safe,step by lia;cbn [candidate andb];fold (rec_at graded n k).
  - destruct graded; apply same;lia.
  - destruct graded;[apply same;lia|apply IHi;[lia|unfold rounds;lia]].
Qed.

Theorem exact_route graded n g i f : i < n ->
  route NormalReduction f (ladder graded n) [] g (value (S i)) (value i) = true <->
  depth graded i <= f.
Proof.
  intro lt. split.
  - intro h. pose proof (route_ok h) as ok.
    assert (public : defeq f (ladder graded n) [] g (value (S i)) (value i) = Accept true).
    { destruct f;[discriminate|]. unfold defeq. rewrite !supported. exact ok. }
    rewrite compare in public by exact lt.
    destruct (Nat.leb_spec (depth graded i) f);[assumption|discriminate].
  - unfold depth. intro le. destruct f as [|[|k]];try lia.
    change ((if core_alpha_eq (value (S i)) (value i) then true else
      via (rec_at graded n k) (S k) (ladder graded n) [] g (value (S i)) (value i)) = true).
    rewrite stale. unfold via.
    assert (no : core_is_true (value i) = false) by (destruct i;reflexivity).
    rewrite no,proof_test by exact lt.
    rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : 2 <= k)).
    unfold rec_at. rewrite !cheap by lia. apply enough;lia.
Qed.

Print Assumptions done.
Print Assumptions change_heads.
Print Assumptions exact_rounds.
Print Assumptions proof_test.
Print Assumptions supported.
Print Assumptions compare.
Print Assumptions typed.
Print Assumptions checked.
Print Assumptions enough.
Print Assumptions exact_route.
