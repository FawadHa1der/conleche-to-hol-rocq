(** Precisely when does one globally selected max arm lose information? *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
From ConLeche Require Import Syntax LevelCompare.
From Joint Require Import Axis.
Import UniverseCompare.
Unset Implicit Arguments.

Definition switch_needed p a b d :=
  LeqSem (LParam p) (LMax a b) d /\
  ~ LeqSem (LParam p) a d /\ ~ LeqSem (LParam p) b d.

Definition base_only p n t d := base_pass t d /\ ~ axis_pass p n t d.
Definition axis_only p n t d := ~ base_pass t d /\ axis_pass p n t d.

Theorem switch_iff p a b d n :
  large_enough n (LMax a b) d ->
  (switch_needed p a b d <->
   (base_only p n a d /\ axis_only p n b d) \/
   (axis_only p n a d /\ base_only p n b d)).
Proof.
  intro Large.
  assert (large_enough n a d /\ large_enough n b d) as [Ha Hb]
    by (unfold large_enough in *; cbn [axis_depth] in Large; lia).
  unfold switch_needed, base_only, axis_only.
  rewrite (two_axis_probes p _ d n Large), (two_axis_probes p _ d n Ha),
    (two_axis_probes p _ d n Hb).
  unfold base_pass, axis_pass. cbn [Level_eval]. lia.
Qed.

Theorem switch_requires_jump p a b d :
  switch_needed p a b d ->
  (d < 0)%Z /\ stable p false (LMax a b) = false.
Proof.
  intro H. split.
  - pose (n := S (axis_depth (LMax a b) + Z.to_nat d)).
    assert (large_enough n (LMax a b) d) as Large by (unfold large_enough, n; lia).
    apply (switch_iff p a b d n Large) in H.
    unfold base_only, axis_only, base_pass in H. lia.
  - destruct H as [Both [Left Right]].
    destruct (stable p false (LMax a b)) eqn:S; [|reflexivity].
    apply (stable_arm p a b d S) in Both. tauto.
Qed.

Print Assumptions switch_iff.
Print Assumptions switch_requires_jump.
