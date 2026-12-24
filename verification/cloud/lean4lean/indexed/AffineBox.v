(** Coordinate ceilings for the sublevel set of an input expression.
    Fix which variables tested by its imax guards are zero. Every
    active occurrence of parameter i below k successors imposes
    xs[i] + k <= b. The ceiling intersects all those constraints.

    A candidate is always evaluated at the end, so infeasible masks
    and constants exceeding b need no separate failure code. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel AffineGuard.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint ceiling z cap e b i :=
  match e with
  | VLZero => cap
  | VLSucc a => ceiling z cap a (Nat.pred b) i
  | VLMax a c => Nat.min (ceiling z cap a b i) (ceiling z cap c b i)
  | VLIMax a c =>
      if off z c then cap
      else Nat.min (ceiling z cap a b i) (ceiling z cap c b i)
  | VLParam j => if i =? j then Nat.min b cap else cap
  end.

Definition coord z cap e b i := if marked z i then 0 else ceiling z cap e b i.
Definition corner d z cap e b := map (coord z cap e b) (seq 0 d).

Lemma ceiling_bound z cap e b i : ceiling z cap e b i <= cap.
Proof.
  revert b. induction e; intro b; cbn [ceiling]; try lia.
  - apply IHe.
  - specialize (IHe1 b); lia.
  - specialize (IHe1 b); destruct (off z e2); lia.
  - destruct (i =? n); lia.
Qed.

Lemma coord_bound z cap e b i : coord z cap e b i <= cap.
Proof.
  unfold coord. destruct (marked z i); [lia|apply ceiling_bound].
Qed.

Lemma dimension d z cap e b : length (corner d z cap e b) = d.
Proof. unfold corner. now rewrite length_map,length_seq. Qed.

Lemma corner_bound d z cap e b :
  Forall (fun x => x <= cap) (corner d z cap e b).
Proof.
  apply Forall_forall. intros x m. apply in_map_iff in m.
  destruct m as [i [<- _]]. apply coord_bound.
Qed.

Lemma read_corner d z cap e b i : i < d ->
  nth i (corner d z cap e b) 0 = coord z cap e b i.
Proof.
  intro h. unfold corner.
  rewrite (nth_indep _ _ (coord z cap e b 0)) by now rewrite length_map,length_seq.
  rewrite map_nth,seq_nth by exact h. reflexivity.
Qed.

Lemma corner_covers d z cap e b : covers z (corner d z cap e b).
Proof.
  intros i m. destruct (lt_dec i d) as [h|h].
  - rewrite read_corner by exact h. unfold coord. now rewrite (proj2 (marked_iff z i) m).
  - apply nth_overflow. rewrite dimension. lia.
Qed.

Lemma corner_le d z cap e b i :
  nth i (corner d z cap e b) 0 <= ceiling z cap e b i.
Proof.
  destruct (lt_dec i d) as [h|h].
  - rewrite read_corner by exact h. unfold coord. destruct (marked z i); lia.
  - rewrite nth_overflow by (rewrite dimension;lia). lia.
Qed.

Lemma active xs a c b z :
  records z xs (support c) -> off z c = false ->
  vlevel_eval xs (VLIMax a c) <= b ->
  vlevel_eval xs a <= b /\ vlevel_eval xs c <= b.
Proof.
  intros rec live h. cbn [vlevel_eval] in h.
  unfold vlevel_imax_nat in h. destruct (vlevel_eval xs c) eqn:e; [|lia].
  pose proof (off_complete rec e). congruence.
Qed.

(** Any feasible point with this pattern is below the ceilings,
    up to the external cap. *)
Lemma upper z xs cap e b i :
  records z xs (tests e) -> vlevel_eval xs e <= b ->
  Nat.min (nth i xs 0) cap <= ceiling z cap e b i.
Proof.
  revert b. induction e as [|a ih|a ih c jh|a ih c jh|j]; intros b rec h; cbn [tests] in rec.
  - cbn [ceiling]. lia.
  - cbn [ceiling]. apply ih; [exact rec|]. cbn [vlevel_eval] in h. lia.
  - apply records_cat in rec as [p q]. cbn [ceiling]. cbn [vlevel_eval] in h.
    apply Nat.min_glb; [apply ih|apply jh]; auto; lia.
  - apply records_cat in rec as [r s]. apply records_cat in s as [p q].
    cbn [ceiling]. destruct (off z c) eqn:f; [lia|].
    destruct (active r f h) as [ha hc]. apply Nat.min_glb; auto.
  - cbn [ceiling]. destruct (Nat.eqb_spec i j) as [->|]; [cbn [vlevel_eval] in h|];lia.
Qed.

(** Holding marked variables at zero and increasing everything else
    up to the ceilings cannot break this input bound. *)
Lemma below z xs ys cap e b :
  records z xs (tests e) -> vlevel_eval xs e <= b -> covers z ys ->
  (forall i, nth i ys 0 <= ceiling z cap e b i) -> vlevel_eval ys e <= b.
Proof.
  revert b. induction e as [|a ih|a ih c jh|a ih c jh|i];
    intros b rec h cv le; cbn [tests] in rec; cbn [ceiling] in le.
  - cbn;lia.
  - cbn [vlevel_eval] in h |- *. pose proof (ih (Nat.pred b) rec ltac:(lia) cv le). lia.
  - apply records_cat in rec as [p q]. cbn [vlevel_eval] in h |- *.
    apply Nat.max_lub.
    + refine (ih b p ltac:(lia) cv _). intro j. specialize (le j);lia.
    + refine (jh b q ltac:(lia) cv _). intro j. specialize (le j);lia.
  - apply records_cat in rec as [r s]. apply records_cat in s as [p q].
    destruct (off z c) eqn:f.
    + cbn [vlevel_eval]. rewrite (off_sound cv f). cbn;lia.
    + destruct (active r f h) as [ha hc].
      assert (la : vlevel_eval ys a <= b).
      { apply (ih b p ha cv). intro j. specialize (le j);lia. }
      assert (lc : vlevel_eval ys c <= b).
      { apply (jh b q hc cv). intro j. specialize (le j);lia. }
      cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (vlevel_eval ys c);lia.
  - specialize (le i). rewrite Nat.eqb_refl in le. cbn [vlevel_eval]. lia.
Qed.

Theorem greatest d z cap e b xs :
  records z xs (tests e) -> covers z xs -> vlevel_eval xs e <= b ->
  vlevel_eval (corner d z cap e b) e <= b /\
  forall i, i < d -> Nat.min (nth i xs 0) cap <= nth i (corner d z cap e b) 0.
Proof.
  intros h p q. split.
  - exact (below h q (@corner_covers d z cap e b) (@corner_le d z cap e b)).
  - intros i t. rewrite read_corner by exact t. unfold coord.
    destruct (marked z i) eqn:m.
    + rewrite (p i (proj1 (marked_iff z i) m));lia.
    + exact (upper cap i h q).
Qed.

Definition candidates d cap e b :=
  map (fun z => corner d z cap e b) (masks (guarded e)).

Lemma candidate_count d cap e b :
  length (candidates d cap e b) = 2 ^ length (guarded e).
Proof. unfold candidates. rewrite length_map. apply mask_count. Qed.

Lemma candidate_bound d cap e b ys :
  In ys (candidates d cap e b) ->
  length ys = d /\ Forall (fun x => x <= cap) ys.
Proof.
  intros m. apply in_map_iff in m. destruct m as [z [<- _]].
  split; [apply dimension|apply corner_bound].
Qed.

(** The same set covers every output level on d variables. In particular
    there is no requirement that the output guards agree on xs and ys. *)
Theorem complete d u b t xs :
  vlevel_eval xs u <= b ->
  exists ys, In ys (candidates d (S t) u b) /\
    vlevel_eval ys u <= b /\
    forall v, vlevel_wf d v -> t < vlevel_eval xs v -> t < vlevel_eval ys v.
Proof.
  intro h. destruct (enumerate xs u) as [z [m [p q]]].
  destruct (greatest d (S t) q p h) as [lo hi].
  exists (corner d z (S t) u b).
  split; [apply in_map_iff;exists z;auto|]. split; [exact lo|].
  intros v w gt.
  assert (le : vlevel_eval (map (clip t) xs) v <= vlevel_eval (corner d z (S t) u b) v).
  { apply (monotone w). intros i u'. rewrite map_zero by reflexivity. apply hi,u'. }
  pose proof (clipped t xs v). unfold clip in *. lia.
Qed.

Theorem leap_corner d u v b xs : vlevel_wf d v -> leap u v b xs ->
  exists ys, In ys (candidates d (S b) u b) /\ leap u v b ys.
Proof.
  intros w [lo hi]. destruct (complete d b lo) as [ys [m [p q]]].
  exists ys. exact (conj m (conj p (q v w hi))).
Qed.

(** One input budget and one cap suffice for escape regardless of
    the original input value. A large free coordinate is preserved by
    the output even after all small positive values shrink to one. *)
Theorem gap_corner d u v xs : vlevel_wf d v -> gap u v xs ->
  exists ys, In ys (candidates d (S (jump u v)) u (S (depth u))) /\ gap u v ys.
Proof.
  intros w h. set (k := vlevel_eval xs u).
  pose proof (proj1 (proj2 (pulsed k (jump u v) xs u)) (le_n k)) as lo.
  pose proof (proj2 (proj2 (pulsed k (jump u v) xs v)) h) as hi.
  destruct (complete d (jump u v) lo) as [ys [m [a c]]].
  specialize (c v w hi). exists ys. split; [exact m|].
  unfold gap. unfold jump in *. lia.
Qed.

Print Assumptions ceiling_bound.
Print Assumptions coord_bound.
Print Assumptions dimension.
Print Assumptions corner_bound.
Print Assumptions read_corner.
Print Assumptions corner_covers.
Print Assumptions corner_le.
Print Assumptions active.
Print Assumptions upper.
Print Assumptions below.
Print Assumptions greatest.
Print Assumptions candidate_count.
Print Assumptions candidate_bound.
Print Assumptions complete.
Print Assumptions leap_corner.
Print Assumptions gap_corner.
