(** Positive-depth competitors for imax recognition. Shifting the
    zeroth axis makes every decisive single-axis query return more
    than one on the common simple target. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis AxisPrefix AxisPrefixDetect
  AxisPrefixNormal HiddenModel HiddenWitness.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition bump := VLSucc (VLParam 0).
Definition F U := VLMax bump (full U).
Definition M0 U := VLMax (VLSucc VLZero) (VLIMax bump (omit U 0)).
Definition Mi U i :=
  match i with
  | 0 => M0 U
  | S j => VLMax bump (mask U (S j))
  end.

Theorem F_spec U : 2 <= U ->
  vlevel_wf U (F U) /\ depth (F U) = 1 /\ recognize U (F U) = true.
Proof.
  intro two. destruct (@collect_scope U (seq 0 U) ltac:(intros j m;apply in_seq in m;lia))
    as [wf [d plain]]. fold (full U) in wf,d,plain.
  assert (w : vlevel_wf U (F U)) by (split;[change (0 < U);lia|exact wf]).
  split;[exact w|]. split.
  - unfold F,bump. cbn [depth]. now rewrite d.
  - apply (proj2 (@eliminate U _ w)). exists (F U). split;[exact w|].
    split;[exact plain|intro xs;reflexivity].
Qed.

Lemma formed U i : 2 <= U -> i < U ->
  vlevel_wf U (Mi U i) /\ depth (Mi U i) = 1.
Proof.
  intros two hi. destruct (@omit_spec U i two hi) as [w [d _]].
  destruct i as [|j];unfold Mi,M0,bump,mask;cbn [depth vlevel_wf];rewrite d.
  - exact (conj (conj I (conj hi w)) eq_refl).
  - assert (p : 0 < U) by lia. exact (conj (conj p (conj hi w)) eq_refl).
Qed.

(** The exceptional branch at zero makes the closed-gate value one
    even when x_0 is large. At i>0 the closed gate forces x_0=0. *)
Lemma gate U i xs : i < U ->
  val xs (Mi U i) =
    if val xs (omit U i) =? 0 then 1 else val xs (F U).
Proof.
  intro hi. unfold F,bump. cbn [vlevel_eval]. rewrite (@full_split U i xs hi).
  destruct i as [|j];unfold Mi,M0,mask,bump;cbn [vlevel_eval];unfold vlevel_imax_nat.
  - destruct (val xs (omit U 0));cbn [Nat.eqb];lia.
  - destruct (val xs (omit U (S j))) eqn:o;[|reflexivity].
    pose proof (proj1 (@omit_zero U (S j) xs) o 0 ltac:(lia) ltac:(lia)).
    cbn [Nat.eqb]. lia.
Qed.

Theorem separation U i xs : 2 <= U -> i < U ->
  (val xs (Mi U i) <> val xs (F U) <-> single U i xs /\ 1 < val xs (F U)).
Proof.
  intros two hi. rewrite (@gate U i xs hi). destruct (Nat.eqb_spec (val xs (omit U i)) 0) as [z|nz].
  - pose proof (proj1 (omit_zero U i xs) z) as rest.
    unfold F,bump. cbn [vlevel_eval]. rewrite (@full_split U i xs hi),z.
    destruct (Nat.eq_dec i 0) as [->|ne].
    + unfold single. intuition lia.
    + specialize (rest 0 ltac:(lia) ltac:(lia)) as x. unfold single. intuition lia.
  - split;[contradiction|]. intros [[_ h] _]. exfalso. now apply nz,omit_zero.
Qed.

Theorem different U i xs : 2 <= U -> i < U ->
  val xs (Mi U i) <> val xs (F U) -> single U i xs /\ 1 < val xs (F U).
Proof. intros two hi. exact (proj1 (@separation U i xs two hi)). Qed.

(** Force a peak at i by going two units above every other input.
    No such peak can persist when the other coordinates vanish. *)
Definition spike U i := map (fun j => if j =? i then 3 else 1) (seq 0 U).

Lemma spike_at U i j : j < U ->
  nth j (spike U i) 0 = if j =? i then 3 else 1.
Proof.
  intro lt. unfold spike. set (f := fun j => if j =? i then 3 else 1).
  assert (a : j < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Lemma high U i : 2 <= U -> i < U -> 3 <= val (spike U i) (Mi U i).
Proof.
  intros two hi. rewrite gate by exact hi.
  destruct (Nat.eqb_spec (val (spike U i) (omit U i)) 0) as [z|nz].
  - set (j := if i =? 0 then 1 else 0).
    assert (m : j < U /\ j <> i) by (unfold j;destruct (Nat.eqb_spec i 0);lia).
    pose proof (proj1 (omit_zero U i _) z j (proj1 m) (proj2 m)) as zero.
    rewrite spike_at in zero by lia. destruct (j =? i);discriminate.
  - unfold F,bump. cbn [vlevel_eval].
    rewrite (@full_split U i _ hi), (@spike_at U i i hi), Nat.eqb_refl. lia.
Qed.

Lemma low U i k : i < U -> val (ray i k) (Mi U i) = 1.
Proof.
  intro hi. rewrite gate by exact hi.
  assert (z : val (ray i k) (omit U i) = 0).
  { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
  now rewrite z.
Qed.

Theorem Mi_spec U i : 2 <= U -> i < U ->
  vlevel_wf U (Mi U i) /\ depth (Mi U i) = 1 /\ recognize U (Mi U i) = false.
Proof.
  intros two hi. destruct (@formed U i two hi) as [wf d].
  split;[exact wf|]. split;[exact d|].
  destruct (recognize U (Mi U i)) eqn:r;[|reflexivity].
  pose proof (at_origin (Mi U i)) as origin.
  pose proof (@high U i two hi) as large.
  pose proof (proj1 (@detect U _ wf) r) as p.
  destruct (@p (spike U i) ltac:(lia)) as (j & t & lt & bound & eq & lower).
  rewrite spike_at in eq by assumption. destruct (Nat.eqb_spec j i) as [->|ne];[|lia].
  specialize (lower (ray i 2)). rewrite ray_at,Nat.eqb_refl,low in lower by assumption. lia.
Qed.

Print Assumptions F_spec.
Print Assumptions formed.
Print Assumptions gate.
Print Assumptions separation.
Print Assumptions different.
Print Assumptions spike_at.
Print Assumptions high.
Print Assumptions low.
Print Assumptions Mi_spec.
