(** Depth-zero witnesses for adaptive imax elimination. Query lists
    may be short or contain arbitrary extra coordinates. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis AxisPrefix AxisPrefixDetect
  AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Fixpoint collect (ps:list nat) :=
  match ps with
  | [] => VLZero
  | i::rest => VLMax (VLParam i) (collect rest)
  end.

Lemma collect_scope U ps : (forall i, In i ps -> i < U) ->
  vlevel_wf U (collect ps) /\ depth (collect ps) = 0 /\ simple (collect ps) = true.
Proof.
  induction ps as [|i ps ih];intro sub;cbn [collect vlevel_wf depth simple];[auto|].
  specialize (ih ltac:(intros j m;apply sub;now right)).
  destruct ih as [a [b c]]. split;[split;[apply sub;now left|assumption]|].
  now rewrite b,c.
Qed.

Lemma collect_lower ps xs i : In i ps -> nth i xs 0 <= val xs (collect ps).
Proof.
  induction ps as [|j ps ih];[contradiction|]. cbn [collect vlevel_eval].
  intros [->|m];[lia|specialize (ih m);lia].
Qed.

Lemma collect_bound ps xs b : (forall i, In i ps -> nth i xs 0 <= b) ->
  val xs (collect ps) <= b.
Proof.
  induction ps as [|j ps ih];intro cap;cbn [collect vlevel_eval];[lia|].
  specialize (ih ltac:(intros i m;apply cap;now right)).
  pose proof (cap j (or_introl eq_refl)). lia.
Qed.

Definition others U i := filter (fun j => negb (j =? i)) (seq 0 U).

Lemma others_spec U i j : In j (others U i) <-> j < U /\ j <> i.
Proof.
  unfold others. rewrite filter_In,in_seq,negb_true_iff,Nat.eqb_neq. lia.
Qed.

Definition full U := collect (seq 0 U).
Definition omit U i := collect (others U i).
Definition mask U i := VLIMax (VLParam i) (omit U i).

Lemma collect_spec U ps : (forall j, In j ps -> j < U) ->
  vlevel_wf U (collect ps) /\ depth (collect ps) = 0 /\ recognize U (collect ps) = true.
Proof.
  intro sub. destruct (@collect_scope U ps sub) as [w [d s]].
  split;[assumption|]. split;[assumption|]. apply (proj2 (@eliminate U _ w)).
  exists (collect ps). split;[assumption|]. split;[assumption|]. intro xs. reflexivity.
Qed.

Theorem full_spec U : 2 <= U ->
  vlevel_wf U (full U) /\ depth (full U) = 0 /\ recognize U (full U) = true.
Proof.
  intros _. apply collect_spec. intros i m. apply in_seq in m. lia.
Qed.

Theorem omit_spec U i : 2 <= U -> i < U ->
  vlevel_wf U (omit U i) /\ depth (omit U i) = 0 /\ recognize U (omit U i) = true.
Proof.
  intros _ _. apply collect_spec. intros j m. apply others_spec in m. tauto.
Qed.

Lemma full_split U i xs : i < U ->
  val xs (full U) = Nat.max (nth i xs 0) (val xs (omit U i)).
Proof.
  intro hi. apply Nat.le_antisymm.
  - apply collect_bound. intros j m. apply in_seq in m.
    destruct (Nat.eq_dec j i) as [->|n];[lia|].
    pose proof (@collect_lower (others U i) xs j ltac:(apply others_spec;lia)).
    unfold omit. lia.
  - apply Nat.max_lub.
    + apply collect_lower,in_seq. lia.
    + apply collect_bound. intros j m. apply others_spec in m. apply collect_lower,in_seq. lia.
Qed.

Lemma omit_zero U i xs :
  val xs (omit U i) = 0 <-> forall j, j < U -> j <> i -> nth j xs 0 = 0.
Proof.
  split.
  - intros z j lt ne. unfold omit in z.
    pose proof (@collect_lower (others U i) xs j ltac:(apply others_spec;lia)). lia.
  - intro h. apply Nat.le_0_r. apply collect_bound. intros j m.
    apply others_spec in m as [lt ne]. rewrite (h j lt ne). lia.
Qed.

Theorem full_agree U i xs : 2 <= U -> i < U -> ~ single U i xs ->
  val xs (mask U i) = val xs (full U).
Proof.
  intros _ hi miss. rewrite (@full_split U i xs hi).
  unfold mask. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (omit U i)) eqn:o;[|reflexivity].
  pose proof (proj1 (@omit_zero U i xs) o) as rest. destruct (nth i xs 0) eqn:t;[reflexivity|].
  exfalso. apply miss. split;[lia|exact rest].
Qed.

Theorem omit_agree U i j xs : 2 <= U -> i < U -> j < U -> single U j xs ->
  val xs (mask U i) = val xs (omit U i).
Proof.
  intros _ hi _ [pos rest]. unfold mask. cbn [vlevel_eval].
  destruct (Nat.eq_dec i j) as [->|ne].
  - rewrite (proj2 (omit_zero U j xs) rest). reflexivity.
  - rewrite (rest i hi ne). unfold vlevel_imax_nat. destruct (val xs (omit U i));reflexivity.
Qed.

Definition marked U i := map (fun j => if j =? i then 2 else 1) (seq 0 U).

Lemma mark_at U i j : j < U ->
  nth j (marked U i) 0 = if j =? i then 2 else 1.
Proof.
  intro lt. unfold marked. set (f := fun j => if j =? i then 2 else 1).
  assert (a : j < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Lemma mark_high U i : 2 <= U -> i < U -> 2 <= val (marked U i) (mask U i).
Proof.
  intros two hi.
  assert (pos : val (marked U i) (omit U i) <> 0).
  { intro h. pose proof (proj1 (@omit_zero U i (marked U i)) h) as z. set (j := if i =? 0 then 1 else 0).
    assert (m : j < U /\ j <> i) by (unfold j;destruct (Nat.eqb_spec i 0);lia).
    specialize (z j (proj1 m) (proj2 m)).
    rewrite mark_at in z by lia. destruct (j =? i);lia. }
  unfold mask. cbn [vlevel_eval]. rewrite mark_at,Nat.eqb_refl by assumption.
  unfold vlevel_imax_nat. destruct (val (marked U i) (omit U i));lia.
Qed.

Theorem mask_spec U i : 2 <= U -> i < U ->
  vlevel_wf U (mask U i) /\ depth (mask U i) = 0 /\ recognize U (mask U i) = false.
Proof.
  intros two hi. destruct (@omit_spec U i two hi) as [w [d _]].
  assert (wf : vlevel_wf U (mask U i)) by exact (conj hi w).
  assert (dep : depth (mask U i) = 0) by exact d.
  split;[exact wf|]. split;[exact dep|].
  destruct (recognize U (mask U i)) eqn:r;[|reflexivity].
  pose proof (@AxisPrefix.at_origin (mask U i)) as origin.
  pose proof (@mark_high U i two hi) as high.
  pose proof (proj1 (@detect U _ wf) r) as p.
  destruct (@p (marked U i) ltac:(lia)) as (j & t & lt & bound & eq & lower).
  rewrite mark_at in eq by assumption. destruct (Nat.eqb_spec j i) as [->|ne];[|lia].
  specialize (lower (ray i 1)). rewrite ray_at,Nat.eqb_refl in lower.
  assert (off : val (ray i 1) (omit U i) = 0).
  { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
  unfold mask in lower. cbn [vlevel_eval] in lower. rewrite off in lower.
  unfold vlevel_imax_nat in lower. lia.
Qed.

Print Assumptions collect_scope.
Print Assumptions collect_lower.
Print Assumptions collect_bound.
Print Assumptions others_spec.
Print Assumptions collect_spec.
Print Assumptions full_spec.
Print Assumptions omit_spec.
Print Assumptions full_split.
Print Assumptions omit_zero.
Print Assumptions full_agree.
Print Assumptions omit_agree.
Print Assumptions mark_at.
Print Assumptions mark_high.
Print Assumptions mask_spec.
