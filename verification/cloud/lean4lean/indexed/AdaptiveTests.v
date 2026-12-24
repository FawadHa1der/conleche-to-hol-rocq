(** Two batches of rank triples, for matching selectors at
    successor depth zero. Batch two depends only on answers in
    batch one. The list of all Boolean supports is still generated. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis RayLabels RaySmall RayMinimum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import MaskCount AdaptiveSupport.

Definition extra U flag i :=
  map (set_at i 2)
    (filter (fun ys => (0 <? atn ys i) && any U flag ys) (grid U 1)).
Definition second U flag :=
  flat_map (extra U flag) (filter (fun i => negb (flag i)) (seq 0 U)).
Definition first U := map axis (seq 0 U).

Lemma size U flag :
  length (second U flag) = inactive U flag * (2^(U-1) - 2^(inactive U flag-1)).
Proof.
  assert (len : forall xs, incl xs (filter (fun i => negb (flag i)) (seq 0 U)) ->
    length (flat_map (extra U flag) xs) = length xs * (2^(U-1) - 2^(inactive U flag-1))).
  { induction xs as [|i xs ih];intro sub;[reflexivity|].
    pose proof (sub i (or_introl eq_refl)) as m. apply filter_In in m as [m h].
    apply in_seq in m. apply negb_true_iff in h.
    cbn [flat_map length Nat.mul]. rewrite length_app,ih by (intros j p;apply sub;now right).
    f_equal. unfold extra. rewrite length_map. apply MaskCount.count;auto;lia. }
  exact (len _ (incl_refl _)).
Qed.

Lemma extra_test U flag i ys :
  i < U -> flag i = false -> bits U ys -> 0 < atn ys i -> any U flag ys = true ->
  In (set_at i 2 ys) (second U flag).
Proof.
  intros lt off bit pos active. apply in_flat_map. exists i. split.
  - apply filter_In. rewrite in_seq,off. split;[lia|reflexivity].
  - unfold extra. apply in_map,filter_In. rewrite andb_true_iff,Nat.ltb_lt. auto.
Qed.

Definition tracks U flag e := forall i, i < U -> flag i = on e i.
Lemma silent U flag e ys i : admitted U e -> tracks U flag e -> 0 < atn ys i ->
  any U flag ys = false -> val (set_at i 2 ys) e = 0.
Proof.
  intros ok mask pos none. apply (proj2 (@axis_clear U e _ ok)).
  intros j lt a. rewrite look by assumption.
  assert (nz : atn ys j = 0).
  { destruct (Nat.eq_dec (atn ys j) 0);[auto|].
    assert (p : any U flag ys = true).
    { apply existsb_exists. exists j. rewrite in_seq,andb_true_iff,Nat.ltb_lt,mask by assumption.
      split;[lia|]. split;[assumption|lia]. }
    congruence. }
  destruct (Nat.eqb_spec j i);[subst;lia|assumption].
Qed.

Theorem enough U flag u v :
  admitted U u -> admitted U v -> tracks U flag u -> tracks U flag v ->
  (forall xs, In xs (second U flag) -> val xs u = val xs v) -> vlevel_equiv u v.
Proof.
  intros hu hv a b agree.
  apply (@RaySmall.sufficient U 0 ltac:(lia) u v (proj1 hu) (proj1 hv) (proj2 hu) (proj2 hv)).
  intros xs m. change (In xs (map (point 2) (marked U))) in m.
  apply in_map_iff in m as [[ys [i|]] [<- mem]];
    apply filter_In in mem as [l w];[|discriminate].
  apply member in l as [bits [lt pos]]. cbn [point fst snd].
  destruct (flag i) eqn:k.
  - rewrite (@saturated U ys i u hu bits pos ltac:(now rewrite <-a)).
    symmetry. apply (@saturated U ys i v hv bits pos). now rewrite <-b.
  - destruct (any U flag ys) eqn:hit.
    + apply agree. exact (@extra_test U flag i ys lt k bits pos hit).
    + now rewrite (@silent U flag u ys i hu a pos hit),(@silent U flag v ys i hv b pos hit).
Qed.

Definition answers := (nat*nat*nat)%type.
Definition row v j w xs := (val xs v,val xs j,val xs w).
Definition flag (rs:list answers) i := 0 <? fst (fst (nth i rs (0,0,0))).
Definition matches (rs:list answers) :=
  forallb (fun '(x,y,z) => (x =? y) && (x =? z)) rs.
Definition run U (ask:list nat -> answers) :=
  let rows := map ask (first U) in
  let more := map ask (second U (flag rows)) in
  matches rows && matches more.

Lemma flags U v j w : tracks U (flag (map (row v j w) (first U))) v.
Proof.
  intros i lt. unfold flag,first. rewrite map_map.
  set (f := fun n => row v j w (axis n)).
  change ((0 <? fst (fst (nth i (map f (seq 0 U)) (0,0,0)))) = on v i).
  assert (b : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ _ (f 0) b).
  rewrite map_nth,seq_nth by assumption. reflexivity.
Qed.

Lemma diagonal xs v j w :
  matches (map (row v j w) xs) = true <->
  forall ys, In ys xs -> val ys v = val ys j /\ val ys v = val ys w.
Proof.
  unfold matches. rewrite forallb_forall. split.
  - intros h ys m. specialize (h _ (in_map (row v j w) xs ys m)).
    unfold row in h. now rewrite andb_true_iff,!Nat.eqb_eq in h.
  - intros h a m. apply in_map_iff in m as [ys [<- p]]. unfold row.
    rewrite andb_true_iff,!Nat.eqb_eq. exact (h ys p).
Qed.

Theorem correct U v j w : admitted U v -> admitted U j -> admitted U w ->
  (run U (row v j w) = true <-> vlevel_equiv v j /\ vlevel_equiv v w).
Proof.
  intros hv hj hw. unfold run. rewrite andb_true_iff,!diagonal.
  split;[|intros [a b];split;intros;auto].
  intros [one two]. set (mark:=flag (map (row v j w) (first U))) in *.
  assert (hd : tracks U mark v) by apply flags.
  assert (same : forall i, i < U -> mark i = on j i /\ mark i = on w i).
  { intros i k. rewrite (hd i k). unfold on.
    destruct (one (axis i) ltac:(apply in_map,in_seq;lia)) as [a b].
    now rewrite <-a,<-b. }
  split.
  - exact (enough hv hj hd (fun i k => proj1 (same i k)) (fun x m => proj1 (two x m))).
  - exact (enough hv hw hd (fun i k => proj2 (same i k)) (fun x m => proj2 (two x m))).
Qed.

Definition cost U t := U + t * (2^(U-1) - 2^(t-1)).

Theorem saving U mark : 2 <= U ->
  length (first U) + length (second U mark) = cost U (inactive U mark) /\
  cost U (inactive U mark) < minimum_size U 0.
Proof.
  intro ge. rewrite size. unfold cost,first,minimum_size.
  rewrite length_map,length_seq. split;[reflexivity|].
  assert (bound : inactive U mark <= U)
    by (unfold inactive;pose proof (filter_length (fun i => negb (mark i)) (seq 0 U)) as h;rewrite length_seq in h;lia).
  set (t:=inactive U mark) in *.
  assert (high : 2 <= 2^(U-1)) by (apply Nat.pow_le_mono_r with (a:=2) (b:=1);lia).
  assert (low : 1 <= 2^(t-1)) by (pose proof (Nat.pow_nonzero 2 (t-1) ltac:(lia));lia).
  destruct (Nat.eq_dec t U) as [->|ne];[rewrite Nat.sub_diag;nia|].
  assert (lt : t * (2^(U-1) - 2^(t-1)) <= (U-1) * (2^(U-1)-1))
    by (apply Nat.mul_le_mono;lia).
  nia.
Qed.

Print Assumptions size.
Print Assumptions extra_test.
Print Assumptions silent.
Print Assumptions enough.
Print Assumptions flags.
Print Assumptions diagonal.
Print Assumptions correct.
Print Assumptions saving.
