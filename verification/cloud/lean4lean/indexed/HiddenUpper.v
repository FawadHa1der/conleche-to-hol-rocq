(** At successor depth zero, one test at height one on each axis
    determines the live set. The lower board passes automatically.
    The last adaptive query needs only heights one and two. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma passive U v : vlevel_wf U v -> depth v = 0 ->
  forall xs, (forall i, i < U -> live v i = true -> nth i xs 0 = 0) ->
  val xs v = 0.
Proof.
  induction v as [|v ih|a ih b jh|a ih b jh|j];cbn [depth live vlevel_eval vlevel_wf];
    intros wf zero xs off;try lia.
  - rewrite (ih (proj1 wf) ltac:(lia) xs), (jh (proj2 wf) ltac:(lia) xs);[reflexivity| |].
    + intros i lt eq. apply off;[exact lt|now rewrite eq,orb_true_r].
    + intros i lt eq. apply off;[exact lt|now rewrite eq].
  - rewrite (jh (proj2 wf) ltac:(lia) xs);[reflexivity|].
    intros i lt eq. apply off;[exact lt|now rewrite eq,orb_true_r].
  - apply off;[assumption|apply Nat.eqb_refl].
Qed.

Lemma low U v : vlevel_wf U v -> depth v = 0 -> fits U v 0 = true.
Proof.
  intros wf dep. unfold fits. rewrite (@passive U v wf dep);[reflexivity|].
  intros i lt flag. rewrite entry_at by assumption. unfold allowance. now rewrite flag.
Qed.

Lemma flag v i : depth v = 0 -> allowance v 1 i =
  (if val (ray i 1) v =? 0 then 2 else 1).
Proof.
  intro d. assert (z : val [] v = 0) by (pose proof (at_origin v);lia).
  unfold allowance,offset. rewrite z. destruct (live v i) eqn:h.
  - pose proof (@dominates v i h (ray i 1)) as le. rewrite ray_at,Nat.eqb_refl in le.
    destruct (Nat.eqb_spec (val (ray i 1) v) 0);[lia|reflexivity].
  - rewrite (@stationary v i h 1),z. reflexivity.
Qed.

Fixpoint probe n (acc:list nat) : machine (S n) :=
  match n with
  | 0 => query acc (fun r => stop (r <=? 1))
  | S k => query (ray k 1) (fun r => probe k ((if r =? 0 then 2 else 1)::acc))
  end.

Lemma scan n v : depth v = 0 -> forall acc,
  run (probe n acc) v = (val (board n v 1 ++ acc) v <=? 1).
Proof.
  intro d. induction n as [|n ih];intro acc;[reflexivity|].
  cbn [probe run]. rewrite ih. unfold board at 2.
  rewrite seq_S, Nat.add_0_l, map_app, <-app_assoc. cbn [map app].
  now rewrite (flag n d).
Qed.

Theorem upper U : solves U (probe U []).
Proof.
  intros v wf dep. rewrite scan,app_nil_r by assumption.
  unfold recognize. assert (z : val [] v = 0) by (pose proof (at_origin v);lia).
  now rewrite z,(low wf dep).
Qed.

(** Every query in the resulting tree uses values at most two,
    even along branches with answers outside the legal range. *)
Fixpoint bounded n (t:machine n) :=
  match t with
  | stop _ => True
  | query xs next => Forall (fun a => a <= 2) xs /\ forall r, bounded (next r)
  end.

Lemma small n : forall acc, Forall (fun a => a <= 2) acc -> bounded (probe n acc).
Proof.
  induction n as [|n ih];intros acc ok;cbn [probe bounded];[auto|].
  split.
  - unfold ray. apply Forall_app. split.
    + apply Forall_forall. intros x i. apply repeat_spec in i. lia.
    + constructor;[lia|constructor].
  - intro r. apply ih. constructor;[destruct (r =? 0);lia|exact ok].
Qed.

Print Assumptions passive.
Print Assumptions low.
Print Assumptions flag.
Print Assumptions scan.
Print Assumptions upper.
Print Assumptions small.
