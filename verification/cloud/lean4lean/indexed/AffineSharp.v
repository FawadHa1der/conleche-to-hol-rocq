(** Worst-case optimality for output-independent finite test suites.
    Fix the input and the cut. If a list of valuations must work for
    every well-scoped output, some inputs force all 2^g candidates,
    where g is the number of distinct variables in input zero tests.
    This is not a time lower bound for deciding a given pair. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel SharedCNF AffineGuard AffineBox.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** At cut one both slots are at most one and at most one is positive.
    Only the negative slot is tested for zero in the input. *)
Definition exclusive i := VLMax (pos i) (VLIMax (VLSucc (pos i)) (neg i)).
Fixpoint wall d :=
  match d with 0 => VLZero | S i => VLMax (exclusive i) (wall i) end.

(** The output carries two through a chain of imax gates. No chosen
    slot alone can exceed the cut. All chosen slots have to be on. *)
Fixpoint demand d (p:nat -> bool) :=
  match d with
  | 0 => VLSucc (VLSucc VLZero)
  | S i => VLIMax (demand i p) (if p i then pos i else neg i)
  end.

Lemma wall_wf d : vlevel_wf (arity d) (wall d).
Proof.
  induction d as [|d ih]; [exact I|]. split.
  - unfold arity,exclusive,pos,neg. cbn [vlevel_wf]. repeat split;lia.
  - eapply vlevel_wf_mono; [|exact ih]. unfold arity;lia.
Qed.

Lemma demand_wf d p : vlevel_wf (arity d) (demand d p).
Proof.
  induction d as [|d ih]; [exact I|]. split.
  - eapply vlevel_wf_mono; [|exact ih]. unfold arity;lia.
  - destruct (p d); unfold arity;cbn [pos neg vlevel_wf];lia.
Qed.

Lemma small_test d i : In i (tests (wall d)) -> i <= d + d.
Proof.
  induction d as [|d ih]; [intros []|].
  change (S (S (d+d)) = i \/ In i (tests (wall d)) -> i <= S d + S d).
  intros [h|h]; [lia|specialize (ih h); lia].
Qed.

Lemma guard_count d : length (guarded (wall d)) = d.
Proof.
  induction d as [|d ih]; [reflexivity|].
  change (length (nodup Nat.eq_dec (S (S (d+d)) :: tests (wall d))) = S d).
  cbn [nodup].
  destruct (in_dec Nat.eq_dec (S (S (d+d))) (tests (wall d))) as [h|h].
  - apply small_test in h. lia.
  - cbn [length]. now f_equal.
Qed.

Lemma realizable d p k : k <= d ->
  leap (wall k) (demand k p) 1 (encode d p 0).
Proof.
  unfold leap. induction k as [|k ih];intro le; [cbn;lia|].
  specialize (ih ltac:(lia)). destruct (@get d p 0 k le) as [a b].
  cbn [wall exclusive demand vlevel_eval].
  destruct (p k);rewrite a,b;cbn [bit negb vlevel_imax_nat];lia.
Qed.

Definition agrees d (p q:nat -> bool) := forall i, i < d -> p i = q i.

Lemma forced d p xs :
  leap (wall d) (demand d p) 1 xs -> agrees d (decode xs) p.
Proof.
  induction d as [|d ih]; [intros _ i bad;lia|].
  intros [lo hi]. cbn [wall exclusive demand vlevel_eval] in lo,hi.
  assert (step : decode xs d = p d /\ leap (wall d) (demand d p) 1 xs).
  { unfold decode,leap. unfold vlevel_imax_nat in *.
    destruct (p d), (vlevel_eval xs (pos d)), (vlevel_eval xs (neg d));
      cbn [Nat.ltb Nat.leb] in *; lia. }
  destruct step as [a b]. intros i le. destruct (Nat.eq_dec i d).
  - now subst.
  - apply (ih b);lia.
Qed.

(** Count by partitioning on the last bit. Duplicates and valuations
    that do not satisfy any demand are allowed in the test suite. *)
Definition half (ys:list (list nat)) d b :=
  filter (fun xs => Bool.eqb (decode xs d) b) ys.

Lemma halves ys d : length (half ys d true) + length (half ys d false) = length ys.
Proof.
  unfold half. induction ys as [|x ys ih]; [reflexivity|].
  cbn [length filter]. destruct (decode x d); cbn [Bool.eqb length];lia.
Qed.

Definition enough d (ys:list (list nat)) :=
  forall p, exists xs, In xs ys /\ agrees d (decode xs) p.

Lemma covers_half d ys b : enough (S d) ys -> enough d (half ys d b).
Proof.
  intros all p. set (q:= fun i => if i =? d then b else p i).
  destruct (all q) as [xs [m e]]. exists xs. split.
  - apply filter_In. split; [exact m|]. apply Bool.eqb_true_iff.
    rewrite (e d ltac:(lia)). unfold q. now rewrite Nat.eqb_refl.
  - intros i le. rewrite (e i ltac:(lia)). unfold q.
    destruct (Nat.eqb_spec i d); [lia|reflexivity].
Qed.

Lemma many d : forall ys, enough d ys -> 2 ^ d <= length ys.
Proof.
  induction d as [|d ih];intros ys h.
  - destruct (h (fun _ => false)) as [xs [m _]].
    destruct ys; [contradiction|cbn;lia].
  - pose proof (ih _ (covers_half true h)).
    pose proof (ih _ (covers_half false h)).
    rewrite Nat.pow_succ_r by lia. pose proof (halves ys d). lia.
Qed.

Definition uniform w u b ys :=
  forall v, vlevel_wf w v -> (exists xs, leap u v b xs) ->
    exists xs, In xs ys /\ leap u v b xs.

Theorem minimum d ys : uniform (arity d) (wall d) 1 ys -> 2 ^ d <= length ys.
Proof.
  intro h. apply many. intro p.
  destruct (h _ (demand_wf d p) (ex_intro _ _ (realizable p (le_n d)))) as [xs [m l]].
  exists xs. split; [exact m|now apply forced].
Qed.

Theorem optimal d :
  let ys := candidates (arity d) 2 (wall d) 1 in
  uniform (arity d) (wall d) 1 ys /\
  length ys = 2 ^ d /\
  forall zs, uniform (arity d) (wall d) 1 zs -> length ys <= length zs.
Proof.
  cbv zeta. rewrite candidate_count,guard_count. split; [|split; [reflexivity|apply minimum]].
  intros v w [xs h]. exact (leap_corner w h).
Qed.

Print Assumptions wall_wf.
Print Assumptions demand_wf.
Print Assumptions small_test.
Print Assumptions guard_count.
Print Assumptions realizable.
Print Assumptions forced.
Print Assumptions halves.
Print Assumptions covers_half.
Print Assumptions many.
Print Assumptions minimum.
Print Assumptions optimal.
