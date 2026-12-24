(** A fixed suite for all level comparisons at a given arity and
    depth. One label for every base and every positive coordinate. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LevelAxis LevelRays LevelTable AffineCount AffineGrid.

Definition label := (list nat * option nat)%type.
Definition active U ys := filter (fun i => 0 <? atn ys i) (seq 0 U).
Definition group U ys : list label :=
  (ys,None) :: map (fun i => (ys,Some i)) (active U ys).
Definition labels U := flat_map (group U) (grid U 1).
Definition point h (p:label) :=
  match snd p with None => fst p | Some i => set_at i h (fst p) end.
Definition suite U d := map (point (S (S d))) (labels U).

Lemma member U ys k : In (ys,k) (labels U) <->
  bits U ys /\ match k with None => True | Some i => i < U /\ 0 < atn ys i end.
Proof.
  unfold labels. rewrite in_flat_map. split.
  - intros [zs [m [e|e]]].
    + injection e as -> <-. auto.
    + apply in_map_iff in e as [i [e ok]]. injection e as -> <-.
      apply filter_In in ok as [range high]. rewrite in_seq in range. apply Nat.ltb_lt in high.
      split;[exact m|lia].
  - intros [m a]. exists ys. split;[exact m|]. destruct k as [i|];[right|now left].
    apply in_map_iff. exists i. split;[reflexivity|]. apply filter_In.
    rewrite in_seq,Nat.ltb_lt. lia.
Qed.

Lemma distinct U : NoDup (labels U).
Proof.
  unfold labels. pose proof (grid_unique U 1) as ok.
  induction ok as [|ys xs fresh _ ih];[constructor|].
  cbn [flat_map]. apply NoDup_app.
  - constructor.
    + intro bad. apply in_map_iff in bad as [i [bad _]]. discriminate.
    + apply injective_map;[apply NoDup_filter,seq_NoDup|congruence].
  - exact ih.
  - intros [zs k] a b. apply in_flat_map in b as [ws [m hit]].
    assert (first : forall z, In (zs,k) (group U z) -> z = zs).
    { intros z [e|e];[congruence|]. apply in_map_iff in e as [i [e _]]. congruence. }
    rewrite (first ws hit),<-(first ys a) in m. contradiction.
Qed.

Lemma active_zero U ys : active (S U) (0::ys) = map S (active U ys).
Proof.
  unfold active. cbn [seq filter atn nth Nat.ltb Nat.leb]. rewrite <- seq_shift.
  induction (seq 0 U) as [|x xs ih];[reflexivity|].
  cbn [filter map nth]. rewrite ih. unfold atn. destruct (nth x ys 0);reflexivity.
Qed.

Lemma active_one U ys : active (S U) (1::ys) = 0 :: map S (active U ys).
Proof.
  unfold active. cbn [seq filter atn nth Nat.ltb Nat.leb]. rewrite <- seq_shift.
  f_equal. induction (seq 0 U) as [|x xs ih];[reflexivity|].
  cbn [filter map nth]. rewrite ih. unfold atn. destruct (nth x ys 0);reflexivity.
Qed.

Lemma count U : length (labels U) = 2^U + U * 2^(U-1).
Proof.
  assert (sum : forall n, length (labels (S n)) = 2 * length (labels n) + 2^n).
  { intro n. unfold labels. cbn [grid seq flat_map]. rewrite <- (length_grid n).
    rewrite app_nil_r,flat_map_app,length_app.
    induction (grid n 1) as [|ys tail ih];[reflexivity|].
    cbn [map flat_map]. rewrite !length_app. unfold group in *. cbn [length].
    rewrite !length_map,active_zero,length_map.
    rewrite active_one. cbn [length]. rewrite length_map. lia. }
  induction U as [|n ih];[reflexivity|]. rewrite sum,ih. replace (S n - 1) with n by lia.
  destruct n;[reflexivity|]. replace (S n - 1) with n by lia.
  rewrite !Nat.pow_succ_r' . ring.
Qed.

Definition complete U d xs := forall u v,
  vlevel_wf U u -> vlevel_wf U v -> depth u <= d -> depth v <= d ->
  (forall ys, In ys xs -> vlevel_eval ys u = vlevel_eval ys v) -> vlevel_equiv u v.

Lemma caught U d xs u v : vlevel_wf U u -> vlevel_wf U v ->
  depth u <= d -> vlevel_eval xs u < vlevel_eval xs v ->
  exists zs, In zs (suite U d) /\ vlevel_eval zs u < vlevel_eval zs v.
Proof.
  intros wu wv cap diff. destruct (least U xs) as [ys [b same]].
  pose proof (minimum b same wu) as small.
  destruct (winner xs wv) as [[_ low]|(i & t & k & nz & _ & eq & low)].
  - exists ys. split;[|specialize (low _ same);lia].
    apply in_map_iff. exists (ys,None). split;[reflexivity|]. apply member. auto.
  - assert (pos : 0 < atn ys i) by (specialize (same i k);lia).
    exists (set_at i (S (S d)) ys). split.
    + apply in_map_iff. exists (ys,Some i). split;[reflexivity|]. apply member. auto.
    + specialize (low _ (chain same (@axes U i (S (S d)) ys pos ltac:(lia)))).
      rewrite look,Nat.eqb_refl in low by assumption.
      pose proof (@project U u wu ys i pos (S (S d)) xs ltac:(lia) (reverse same)). lia.
Qed.

Theorem enough U d : complete U d (suite U d).
Proof.
  intros u v wu wv du dv ok xs.
  destruct (Nat.lt_trichotomy (vlevel_eval xs u) (vlevel_eval xs v)) as [e|[e|e]];[|exact e|].
  - destruct (caught wu wv du e) as [zs [p h]]. rewrite (ok zs p) in h. lia.
  - destruct (caught wv wu dv e) as [zs [p h]]. rewrite (ok zs p) in h. lia.
Qed.

Print Assumptions member.
Print Assumptions distinct.
Print Assumptions active_zero.
Print Assumptions active_one.
Print Assumptions count.
Print Assumptions caught.
Print Assumptions enough.
