(** Board tests from black-box answers at the origin and on high axes.
    Depth is an upper bound supplied to the decision procedure. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive
  AxisPrefix AxisPrefixRow AxisPrefixDetect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma zero_board U v : vlevel_wf U v -> val [] v = 0 -> fits U v 0 = true.
Proof.
  intros wf z. unfold fits. apply Nat.leb_le,Nat.nlt_ge. intro gt.
  destruct (@source U v (board U v 0) wf z gt) as (i & lt & pos & low).
  pose proof (proj2 (live_exact v i) low) as l.
  rewrite entry_at in pos by assumption. unfold allowance in pos. rewrite l in pos. lia.
Qed.

(** A violation above the successor depth persists when we raise every
    positive coordinate by one. The next board dominates that shift. *)
Lemma from_high U v b : vlevel_wf U v -> depth v <= b ->
  fits U v (S b) = true -> fits U v b = true.
Proof.
  intros wf d f. unfold fits in *. apply Nat.leb_le in f.
  apply Nat.leb_le,Nat.nlt_ge. intro gt.
  pose proof (raised 1 (board U v b) v) as r. cbv zeta in r.
  assert (h : val (map (raise 1) (board U v b)) v <= val (board U v (S b)) v).
  { apply (@mono U _ _ _ wf). intros i m. rewrite map_zero by reflexivity.
    rewrite !entry_at by assumption. unfold allowance. destruct (live v i).
    - unfold raise. destruct (b - offset v i) eqn:e;lia.
    - cbn [raise]. lia. }
  lia.
Qed.

Theorem redundant U v : vlevel_wf U v ->
  (val [] v = 0 \/ depth v <= val [] v) ->
  recognize U v = fits U v (S (val [] v)).
Proof.
  intros wf edge. unfold recognize.
  destruct (fits U v (S (val [] v))) eqn:h;[rewrite andb_true_r|now rewrite andb_false_r].
  destruct edge as [z|d].
  - rewrite z. exact (@zero_board U v wf z).
  - exact (@from_high U v (val [] v) wf d h).
Qed.

Theorem one_board U v : vlevel_wf U v -> depth v <= 1 ->
  recognize U v = fits U v (S (val [] v)).
Proof. intros wf d. apply redundant;[assumption|lia]. Qed.

Definition high d := S (S d).
Definition digit d c b r :=
  if high d <=? r then b - Nat.min c (r - high d) else S b.

Lemma slope v i d : depth v <= d -> live v i = true ->
  val (ray i (high d)) v - high d = val (ray i (height v)) v - height v.
Proof.
  intros dep l.
  pose proof (@dominates v i l (ray i (high d))) as big.
  pose proof (@dominates v i l (ray i (height v))) as small.
  rewrite ray_at,Nat.eqb_refl in big,small.
  destruct (tall_bound v v i) as [cap [_ pos]]. fold (height v) in cap,pos.
  assert (le : height v <= high d) by (unfold high,height,tall;lia).
  pose proof (@project i v (high d) (height v) ltac:(lia) pos).
  pose proof (@project i v (height v) (high d) pos ltac:(lia)). lia.
Qed.

Theorem digit_exact d i v b : depth v <= d ->
  digit d (val [] v) b (val (ray i (high d)) v) = allowance v b i.
Proof.
  intro dep. unfold digit,allowance. destruct (live v i) eqn:l.
  - pose proof (@dominates v i l (ray i (high d))) as big.
    rewrite ray_at,Nat.eqb_refl in big.
    rewrite (proj2 (Nat.leb_le _ _) big),(@slope v i d dep l). reflexivity.
  - rewrite (@stationary v i l (high d)). pose proof (AxisPrefix.at_origin v).
    destruct (Nat.leb_spec (high d) (val [] v));[unfold high in *;lia|reflexivity].
Qed.

Definition answers d U v := map (fun i => val (ray i (high d)) v) (seq 0 U).
Definition prepare d c b rs := map (digit d c b) rs.

Lemma prepared d U v b : depth v <= d ->
  prepare d (val [] v) b (answers d U v) = board U v b.
Proof.
  intro dep. unfold prepare,answers,board. rewrite map_map.
  apply map_ext. intro i. now apply digit_exact.
Qed.

Definition check d c b rs v := val (prepare d c b rs) v <=? b.
Theorem two_tests U v d : depth v <= d ->
  let c := val [] v in let rs := answers d U v in
  check d c c rs v && check d c (S c) rs v = recognize U v.
Proof.
  intro dep. cbv zeta. unfold check. rewrite !prepared by assumption. reflexivity.
Qed.

Theorem one_test U v : vlevel_wf U v -> depth v <= 1 ->
  check 1 (val [] v) (S (val [] v)) (answers 1 U v) v = recognize U v.
Proof.
  intros wf dep. unfold check. rewrite prepared by assumption.
  symmetry. exact (@one_board U v wf dep).
Qed.

Theorem prepare_bound d c b rs : b <= S d ->
  Forall (fun x => x <= high d) (prepare d c b rs).
Proof.
  intro le. apply Forall_forall. intros y m. apply in_map_iff in m as [x [<- _]].
  unfold digit. destruct (high d <=? x);unfold high;lia.
Qed.

Print Assumptions zero_board.
Print Assumptions from_high.
Print Assumptions redundant.
Print Assumptions one_board.
Print Assumptions slope.
Print Assumptions digit_exact.
Print Assumptions prepared.
Print Assumptions two_tests.
Print Assumptions one_test.
Print Assumptions prepare_bound.
