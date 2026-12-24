(** A sharp lower bound on coordinate heights, independent of query
    count. For each j, all other coordinates i must rise above d+1
    on the actual run of the solver on y_j+d. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis AxisPrefix AxisPrefixDetect
  AxisPrefixNormal HiddenModel HiddenCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition veiled d i j :=
  VLMax (shift j d) (VLIMax (VLParam i) (VLParam j)).

Lemma shift_eval j d xs : val xs (shift j d) = nth j xs 0 + d.
Proof. exact (proj2 (proj2 (@shift_spec (S j) j d (le_n _))) xs). Qed.

Lemma positive U d j : j < U ->
  vlevel_wf U (shift j d) /\ depth (shift j d) = d /\
  recognize U (shift j d) = true.
Proof.
  intro lt. destruct (@shift_spec U j d lt) as [wf [s e]].
  split;[assumption|]. split.
  - clear. induction d;cbn;congruence.
  - apply (proj2 (@eliminate U _ wf)). exists (shift j d).
    split;[assumption|]. split;[assumption|]. intro xs;reflexivity.
Qed.

Lemma disagreement d i j xs :
  val xs (veiled d i j) <> val xs (shift j d) <->
    0 < nth j xs 0 /\ nth j xs 0 + d < nth i xs 0.
Proof.
  unfold veiled. cbn [vlevel_eval]. rewrite shift_eval.
  unfold vlevel_imax_nat. destruct (nth j xs 0);lia.
Qed.

Lemma indistinguishable d i j xs : nth i xs 0 <= S d ->
  val xs (veiled d i j) = val xs (shift j d).
Proof.
  intro le. pose proof (disagreement d i j xs). lia.
Qed.

Definition spike U d i j :=
  map (fun k => if k =? i then S (S d) else if k =? j then 1 else 0) (seq 0 U).

Lemma spike_at U d i j k : k < U ->
  nth k (spike U d i j) 0 =
    if k =? i then S (S d) else if k =? j then 1 else 0.
Proof.
  intro lt. unfold spike.
  set (f := fun k => if k =? i then S (S d) else if k =? j then 1 else 0).
  assert (a : k < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Lemma spike_spec U d i j : i < U -> j < U -> i <> j ->
  Forall (fun x => x <= S (S d)) (spike U d i j) /\
  val (spike U d i j) (veiled d i j) = S (S d) /\
  val (spike U d i j) (shift j d) = S d.
Proof.
  intros hi hj ne. split.
  - apply Forall_forall. intros x m. apply in_map_iff in m as [k [<- _]].
    destruct (k =? i),(k =? j);lia.
  - unfold veiled. cbn [vlevel_eval]. rewrite shift_eval.
    rewrite !spike_at by assumption.
    rewrite !Nat.eqb_refl,(proj2 (Nat.eqb_neq _ _) (not_eq_sym ne)).
    unfold vlevel_imax_nat. lia.
Qed.

Lemma negative U d i j : i < U -> j < U -> i <> j ->
  vlevel_wf U (veiled d i j) /\ depth (veiled d i j) = d /\
  recognize U (veiled d i j) = false.
Proof.
  intros hi hj ne. destruct (@positive U d j hj) as [wf [dep _]].
  assert (w : vlevel_wf U (veiled d i j)) by exact (conj wf (conj hi hj)).
  split;[assumption|]. split.
  - unfold veiled. cbn [depth]. lia.
  - destruct (recognize U (veiled d i j)) eqn:e;[|reflexivity].
    pose proof (proj1 (@detect U _ w) e) as p.
    assert (z : val [] (veiled d i j) = d).
    { rewrite indistinguishable,shift_eval by (destruct i;cbn;lia). destruct j;reflexivity. }
    destruct (@spike_spec U d i j hi hj ne) as [_ [hit _]].
    destruct (@p (spike U d i j) ltac:(lia)) as (k & t & m & cap & eq & low).
    rewrite spike_at in eq by assumption.
    destruct (Nat.eqb_spec k i) as [->|diff];[|destruct (k =? j);lia].
    specialize (low (ray i (S (S d)))).
    unfold veiled in low. cbn [vlevel_eval] in low. rewrite shift_eval,!ray_at in low.
    rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq _ _) (not_eq_sym ne)) in low.
    unfold vlevel_imax_nat in low. lia.
Qed.

Theorem exposed U d n (t:machine n) i j :
  solves_at U d t -> i < U -> j < U -> i <> j ->
  exists xs, In xs (transcript t (shift j d)) /\
    0 < nth j xs 0 /\ nth j xs 0 + d < nth i xs 0.
Proof.
  intros ok hi hj ne.
  destruct (@positive U d j hj) as [w [a yes]].
  destruct (@negative U d i j hi hj ne) as [v [b no]].
  assert (diff : run t (veiled d i j) <> run t (shift j d)).
  { rewrite (ok _ w ltac:(lia)),(ok _ v ltac:(lia)),yes,no. discriminate. }
  destruct (separate diff) as (xs & m & e).
  exists xs. split;[exact m|now apply disagreement].
Qed.

Theorem needed U d n (t:machine n) : 2 <= U -> solves_at U d t ->
  forall i, i < U -> exists v xs,
    vlevel_wf U v /\ depth v = d /\ recognize U v = true /\
    In xs (transcript t v) /\ S (S d) <= nth i xs 0.
Proof.
  intros two ok i hi. set (j := if i =? 0 then 1 else 0).
  assert (a : j < U /\ i <> j) by (unfold j;destruct (Nat.eqb_spec i 0);lia).
  destruct (@exposed U d n t i j ok hi (proj1 a) (proj2 a)) as (xs & m & h & e).
  destruct (@positive U d j (proj1 a)) as [w [dep yes]].
  exists (shift j d),xs. repeat split;auto;lia.
Qed.

Print Assumptions shift_eval.
Print Assumptions positive.
Print Assumptions disagreement.
Print Assumptions indistinguishable.
Print Assumptions spike_at.
Print Assumptions spike_spec.
Print Assumptions negative.
Print Assumptions exposed.
Print Assumptions needed.
