(** At depths zero and one the high samples alone cover all
    nonempty supports. Only depth one needs the all-zero sample. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis LevelTable RayLabels.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition marked U := filter
  (fun p : label => match snd p with Some _ => true | None => false end) (labels U).
Definition small U d :=
  (if d =? 0 then [] else [repeat 0 U]) ++ map (point (S (S d))) (marked U).

Lemma number U : length (marked U) = U * 2^(U-1).
Proof.
  assert (split_count : length (labels U) = length (grid U 1) + length (marked U)).
  { unfold marked,labels. induction (grid U 1) as [|ys tail ih]; [reflexivity|].
    cbn [flat_map length]. rewrite filter_app,!length_app.
    unfold group. cbn [length filter snd].
    assert (all : forall xs, filter
      (fun p : label => match snd p with Some _ => true | None => false end)
      (map (fun i => (ys,Some i)) xs) = map (fun i => (ys,Some i)) xs).
    { intro xs. induction xs as [|x xs jh];[reflexivity|]. cbn [map filter snd]. now rewrite jh. }
    rewrite all. unfold group in ih. lia. }
  rewrite count,length_grid in split_count. lia.
Qed.

Lemma size U d :
  length (small U d) = (if d =? 0 then 0 else 1) + U * 2^(U-1).
Proof.
  unfold small. rewrite length_app,length_map,number. destruct (d =? 0);reflexivity.
Qed.

Lemma raised U d ys i : bits U ys -> i < U -> 0 < atn ys i ->
  In (set_at i (S (S d)) ys) (small U d).
Proof.
  intros b k pos. unfold small. apply in_or_app. right.
  apply in_map_iff. exists (ys,Some i). split; [reflexivity|].
  apply filter_In. split; [apply member;auto|reflexivity].
Qed.

Lemma representative U d ys : bits U ys -> 0 < d ->
  exists zs, In zs (small U d) /\ mask U ys zs.
Proof.
  intros b pos. destruct (find (fun i => 0 <? atn ys i) (seq 0 U)) as [i|] eqn:seek.
  - apply find_some in seek as [k h]. apply in_seq in k. apply Nat.ltb_lt in h.
    exists (set_at i (S (S d)) ys). split;[apply raised;auto;lia|apply axes;lia].
  - exists (repeat 0 U). split.
    + unfold small. apply in_or_app. left. destruct d;[lia|now left].
    + intros j k. assert (inrange : In j (seq 0 U)) by (apply in_seq;lia).
      pose proof (find_none _ _ seek j inrange) as z.
      apply Nat.ltb_ge in z. unfold atn in *. rewrite nth_repeat. lia.
Qed.

Lemma distinguish U d xs u v :
  d <= 1 -> vlevel_wf U u -> vlevel_wf U v -> depth u <= d -> depth v <= d ->
  vlevel_eval xs u < vlevel_eval xs v ->
  exists zs, In zs (small U d) /\ vlevel_eval zs u < vlevel_eval zs v.
Proof.
  intros cap wu wv du dv diff. destruct (least U xs) as [ys [b same]].
  destruct (winner xs wv) as [[bound low]|(i & t & k & nz & _ & eq & low)].
  - destruct (representative (d:=d) b ltac:(lia)) as [zs [m valid]].
    pose proof (chain same valid) as support.
    pose proof (zero wu support) as z. specialize (low _ support).
    exists zs. split;[exact m|lia].
  - assert (pos : 0 < atn ys i) by (specialize (same i k);lia).
    exists (set_at i (S (S d)) ys). split; [apply raised;assumption|].
    specialize (low _ (chain same (@axes U i (S (S d)) ys pos ltac:(lia)))).
    rewrite look,Nat.eqb_refl in low by assumption.
    pose proof (minimum b same wu) as base.
    pose proof (@project U u wu ys i pos (S (S d)) xs ltac:(lia) (reverse same)). lia.
Qed.

Theorem sufficient U d : d <= 1 -> complete U d (small U d).
Proof.
  intros cap u v wu wv du dv ok xs.
  destruct (Nat.lt_trichotomy (vlevel_eval xs u) (vlevel_eval xs v)) as [e|[e|e]];[|exact e|].
  - destruct (distinguish cap wu wv du dv e) as [zs [p h]]. rewrite (ok zs p) in h. lia.
  - destruct (distinguish cap wv wu dv du e) as [zs [p h]]. rewrite (ok zs p) in h. lia.
Qed.

Print Assumptions number.
Print Assumptions size.
Print Assumptions raised.
Print Assumptions representative.
Print Assumptions distinguish.
Print Assumptions sufficient.
