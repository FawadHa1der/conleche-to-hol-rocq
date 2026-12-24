(** Exact nonadaptive evaluation complexity of LeanPort level equivalence
    for every arity and successor depth. No bound on competing values. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis LevelTable AffineGrid
  RayLabels RaySeparate RayOptimal RaySmall RayHalf.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition blank U := repeat 0 U.

Lemma included U : In (blank U) (grid U 1).
Proof.
  apply grid_exact. split;[apply repeat_length|]. unfold blank.
  induction U;constructor;auto.
Qed.

Lemma witness U ys k : In (ys,k) (labels U) ->
  (k = None -> ys = blank U) ->
  hit U (ys,k) (twice (point 2 (ys,k))).
Proof.
  rewrite member. intros [b valid] zero. unfold hit. cbn [fst snd]. apply iff_hit.
  destruct k as [i|].
  - destruct valid as [lt pos].
    change (1 < atn (twice (set_at i 2 ys)) i /\
      forall j, j < U -> (i =? j) = false ->
        atn (twice (set_at i 2 ys)) j < atn (twice (set_at i 2 ys)) i /\
        (atn (twice (set_at i 2 ys)) j = 0 <-> atn ys j = 0)).
    rewrite index,look,Nat.eqb_refl by assumption. split;[lia|].
    intros j small off. apply Nat.eqb_neq in off. rewrite index,look by assumption.
    destruct (Nat.eqb_spec j i);pose proof (bit j b);lia.
  - rewrite (zero eq_refl). split;[exact (Nat.lt_succ_diag_r _)|].
    intros j lt _. change (atn (twice (blank U)) j < 2 /\
      (atn (twice (blank U)) j = 0 <-> atn (blank U) j = 0)).
    rewrite index. unfold atn,blank. rewrite nth_repeat. lia.
Qed.

Lemma observed U d tests ys k : complete U d tests -> In (ys,k) (labels U) ->
  (k = None -> ys = blank U /\ 0 < d) ->
  exists zs, In zs (map twice tests) /\ hit U (ys,k) zs.
Proof.
  intros all mem none.
  assert (ok : vlevel_wf U (signal k) /\ depth (signal k) <= d).
  { pose proof (proj1 (member _ _ _) mem) as [_ good].
    destruct k;[split;[exact (proj1 good)|apply Nat.le_0_l]|split;[exact I|exact (proj2 (none eq_refl))]]. }
  destruct (@bounds ys k U U d (le_n _) (proj1 ok) (proj2 ok)) as (a & b & c & e).
  set (l := base ys k U). set (r := VLMax l (gate ys k U)).
  destruct (find (fun xs => negb (vlevel_eval xs l =? vlevel_eval xs r)) tests) as [xs|] eqn:f.
  - apply find_some in f as [m h]. apply negb_true_iff,Nat.eqb_neq in h.
    exists (twice xs). split;[apply in_map;exact m|apply lift;exact h].
  - exfalso. pose proof (witness mem (fun h => proj1 (none h))) as diff.
    apply lift in diff. apply diff. apply (@all l r a (conj a b) c ltac:(unfold r,l;cbn [depth];lia)).
    intros xs m. pose proof (find_none _ _ f xs m) as hit.
    now apply negb_false_iff,Nat.eqb_eq in hit.
Qed.

(** Add back the omitted base samples. Every depth-two label then
    has a witness, so the depth-two lower bound applies unchanged. *)
Lemma pad U d tests extra : complete U d tests ->
  (forall ys, bits U ys -> In ys extra \/ (ys = blank U /\ 0 < d)) ->
  length (labels U) <= length (map twice tests ++ extra).
Proof.
  intros ok fill. apply lower. intros [ys k] m. destruct k as [i|].
  - destruct (observed ok m ltac:(discriminate)) as [xs [h hit]].
    exists xs. split;[apply in_or_app;auto|exact hit].
  - destruct (fill ys (proj1 (proj1 (member _ _ _) m))) as [a|a].
    + exists ys. split;[apply in_or_app;auto|exact (sample m)].
    + destruct (observed ok m (fun _ => a)) as [xs [h hit]].
      exists xs. split;[apply in_or_app;auto|exact hit].
Qed.

Lemma minimal U d tests : complete U d tests -> length (small U d) <= length tests.
Proof.
  intro ok. rewrite size. destruct d as [|d].
  - pose proof (pad ok (extra:=grid U 1) (fun ys m => or_introl m)) as cap.
    rewrite count,length_app,length_map,length_grid in cap. cbn [Nat.eqb]. lia.
  - destruct (in_split _ _ (included U)) as [left [right eq]].
    assert (fill : forall ys, bits U ys -> In ys (left ++ right) \/ (ys = blank U /\ 0 < S d)).
    { unfold bits. rewrite eq. intro ys. rewrite !in_app_iff. cbn [In]. intros [h|[<-|h]];auto with arith. }
    pose proof (pad ok fill) as cap. pose proof (length_grid U) as len.
    rewrite count,length_app,length_map,length_app in cap. rewrite eq,length_app in len.
    cbn [Nat.eqb length] in *. lia.
Qed.

Definition samples U d := if d <=? 1 then small U d else suite U d.
Definition minimum_size U d :=
  U * 2^(U-1) + match d with 0 => 0 | 1 => 1 | _ => 2^U end.

Theorem exact U d :
  complete U d (samples U d) /\ length (samples U d) = minimum_size U d /\
  forall tests, complete U d tests -> minimum_size U d <= length tests.
Proof.
  unfold samples,minimum_size. destruct (Nat.leb_spec d 1) as [lo|hi].
  - split;[apply sufficient;assumption|]. rewrite size.
    split;[destruct d as [|[|d]];cbn [Nat.eqb];lia|].
    intros tests ok. pose proof (minimal ok) as cap. rewrite size in cap.
    destruct d as [|[|d]];cbn [Nat.eqb] in *;lia.
  - destruct (optimal U hi) as [ok [len best]]. split;[exact ok|].
    split;[destruct d as [|[|d]];lia|].
    intros tests h. specialize (best tests h). destruct d as [|[|d]];lia.
Qed.

Definition decide U d u v :=
  forallb (fun xs => vlevel_eval xs u =? vlevel_eval xs v) (samples U d).

Theorem correct U d u v :
  vlevel_wf U u -> vlevel_wf U v -> depth u <= d -> depth v <= d ->
  (decide U d u v = true <-> vlevel_equiv u v).
Proof.
  intros wu wv du dv. unfold decide. rewrite forallb_forall. split.
  - intro ok. apply (proj1 (exact U d) u v wu wv du dv). intros ys m. apply Nat.eqb_eq,ok,m.
  - intros eq xs _. apply Nat.eqb_eq,eq.
Qed.

Example counts :
  map (fun d => map (fun U => length (samples U d)) [0;1;2;4]) [0;1;2] =
    [[0;1;4;32];[1;2;5;33];[1;3;8;48]].
Proof. reflexivity. Qed.

Print Assumptions included.
Print Assumptions witness.
Print Assumptions observed.
Print Assumptions pad.
Print Assumptions minimal.
Print Assumptions exact.
Print Assumptions correct.
Print Assumptions counts.
