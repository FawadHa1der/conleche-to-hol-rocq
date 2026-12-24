(** On one coordinate, unit and double-unit probes measure the
    obstruction to eliminating imax at the origin at every depth. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma project_one v xs k : vlevel_wf 1 v -> 0 < nth 0 xs 0 -> 0 < k ->
  val xs v <= val [1] v \/ val xs v + k <= val [k] v + nth 0 xs 0.
Proof.
  intros wf pos kp.
  pose proof (@project 0 v (nth 0 xs 0) k pos kp) as p.
  assert (le : val xs v <= val (ray 0 (nth 0 xs 0)) v).
  { apply (@mono 1 _ _ _ wf). intros i lt. replace i with 0 by lia. reflexivity. }
  change (val (ray 0 (nth 0 xs 0)) v <= val [1] v \/
    val (ray 0 (nth 0 xs 0)) v + k <= val [k] v + nth 0 xs 0) in p. lia.
Qed.

Lemma above v xs : vlevel_wf 1 v -> val [] v < val xs v ->
  0 < nth 0 xs 0 /\ nth 0 xs 0 <= val xs v.
Proof.
  intros wf gt. split.
  - apply Nat.nle_gt. intro z. revert gt. apply Nat.le_ngt.
    apply (@mono 1 _ _ _ wf). intros i lt. replace i with 0 by lia. exact z.
  - destruct (live v 0) eqn:l;[exact (@dominates v 0 l xs)|].
    pose proof (@stationary v 0 l (nth 0 xs 0)) as st.
    assert (le : val xs v <= val (ray 0 (nth 0 xs 0)) v).
    { apply (@mono 1 _ _ _ wf). intros i lt. replace i with 0 by lia. reflexivity. }
    lia.
Qed.

Definition test c a b := (a <=? c) || ((a =? S c) && (a <? b)).

Theorem exact v : vlevel_wf 1 v ->
  recognize 1 v = test (val [] v) (val [1] v) (val [2] v).
Proof.
  intro wf. apply eq_true_iff_eq. rewrite (detect wf).
  unfold test. rewrite orb_true_iff,andb_true_iff,Nat.leb_le,Nat.eqb_eq,Nat.ltb_lt.
  split.
  - intro good. destruct (Nat.lt_ge_cases (val [] v) (val [1] v)) as [rise|flat];[|auto].
    destruct (good [1] rise) as (i & t & m & cap & e & low).
    replace i with 0 in * by lia. specialize (low [2]). cbn [nth] in e,low. lia.
  - intros check xs gt. destruct (@above v xs wf gt) as [pos le].
    pose proof (@project_one v xs 1 wf pos (le_n 1)) as unit.
    exists 0,(val xs v - nth 0 xs 0). repeat split;try lia.
    intro ys. destruct (Nat.eq_dec (nth 0 ys 0) 0) as [z|nz].
    + pose proof (@mono 1 v [] ys wf ltac:(intros [|i] _;apply Nat.le_0_l)). lia.
    + assert (p : 0 < nth 0 ys 0) by lia.
      pose proof (@under 1 v 0 ys (nth 0 ys 0) wf (le_n _)) as sub.
      change (val [nth 0 ys 0] v <= val ys v) in sub.
      pose proof (@project_one v xs _ wf pos p).
      pose proof (@project_one v [2] _ wf ltac:(cbn;lia) p) as two.
      cbn [nth] in two. lia.
Qed.

(** Depth one rules out a hidden plateau above the unit answer. *)
Lemma shallow v : vlevel_wf 1 v -> depth v <= 1 ->
  recognize 1 v = (val [1] v <=? S (val [] v)).
Proof.
  intros wf d. rewrite (exact wf). apply eq_true_iff_eq.
  unfold test. rewrite orb_true_iff,andb_true_iff,Nat.leb_le,Nat.eqb_eq,Nat.ltb_lt,Nat.leb_le.
  destruct (Nat.lt_ge_cases (val [] v) (val [1] v)) as [rise|flat];[|lia].
  pose proof (raised 1 [1] v) as step. change
    ((val [1] v = 0 <-> val [2] v = 0) /\ val [2] v <= val [1] v + 1 /\
      (depth v < val [1] v -> val [2] v = val [1] v + 1)) in step.
  destruct (live v 0) eqn:l.
  - pose proof (@dominates v 0 l [2]) as le. cbn [nth] in le. lia.
  - pose proof (@stationary v 0 l 1) as eq. change (val [1] v = val [] v) in eq. lia.
Qed.

Print Assumptions project_one.
Print Assumptions above.
Print Assumptions exact.
Print Assumptions shallow.
