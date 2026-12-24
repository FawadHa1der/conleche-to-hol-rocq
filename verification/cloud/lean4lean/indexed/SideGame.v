(** Each outside line can share a probe with two ordinary winners.
    First measure a row dominating the outside unit vector. The
    second query raises the signal beyond that answer. Its exact
    excess picks which one of the two winners to ask last. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SignalRoute.
From Joint Require GuardLimit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

(** On equal supports, if moving from the first to the second point
    increases the answer, a further increase of the active coordinate
    propagates in full. The step size may be arbitrarily large. *)
Definition span d a b c :=
  a<=b /\ b<=c /\ c<=b+d /\ (a=0 -> c=0) /\ (a<b -> c=b+d).

Lemma through d p x y u :
  (forall i,span d (nth i p 0) (nth i x 0) (nth i y 0)) ->
  span d (val p u) (val x u) (val y u).
Proof.
  intro all. induction u as [|u ih|u ih v jh|u ih v jh|i].
  - unfold span. cbn [vlevel_eval]. lia.
  - unfold span in *. cbn [vlevel_eval]. lia.
  - unfold span in *. cbn [vlevel_eval]. lia.
  - unfold span in *. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val p v),(val x v),(val y v);lia.
  - apply all.
Qed.

Lemma ray h k j d u q : 0<d -> d<=q ->
  span (q-d) (val (line h k j 1) u)
    (val (line h k j d) u) (val (line h k j q) u).
Proof.
  intros pos le. apply through. intro i. unfold span.
  destruct (Nat.eq_dec i (h+k)) as [->|ne].
  - rewrite !endpt. lia.
  - rewrite (@SignalRoute.fixed h k j 1 q i ne),
      (@SignalRoute.fixed h k j d q i ne). lia.
Qed.

Definition height d r := S (Nat.max d r).

Definition choose h k j d (y:list nat) q v :=
  if v<=?q+2 then line h k j d else y.

Theorem turn h k j d u r y :
  0<d -> j<k -> val (axis (h+j)) u<=r ->
  (forall i,nth i (line h k j 1) 0<=nth i y 0) ->
  let q:=height d r in
  let v:=val (line h k j q) u in
  (v<q <-> route h k j u) /\
  (val (choose h k j d y q v) u<=S (S d) <->
    val (line h k j d) u<=S (S d) \/ val y u<=S (S d)).
Proof.
  intros pos lt hi le q v. split.
  - symmetry. apply ray_test. rewrite side_base by assumption. unfold q,height. lia.
  - pose proof (@ray h k j d u q pos ltac:(unfold q,height;lia)) as law.
    pose proof (@GuardLimit.monotone u _ _ le). unfold span in law. fold v in law.
    assert (d<=q) by (unfold q,height;lia).
    unfold choose. destruct (Nat.leb_spec v (q+2));lia.
Qed.

Theorem probe h k j d u a y :
  0<d -> j<k -> 0<nth (h+j) a 0 ->
  (forall i,nth i (line h k j 1) 0<=nth i y 0) ->
  let q:=height d (val a u) in
  let v:=val (line h k j q) u in
  (v<q <-> route h k j u) /\
  (val (choose h k j d y q v) u<=S (S d) <->
    val (line h k j d) u<=S (S d) \/ val y u<=S (S d)).
Proof.
  intros pos lt active. apply turn;[assumption|assumption|]. apply GuardLimit.monotone.
  intro i. unfold axis. rewrite slot. destruct (Nat.eqb_spec i (h+j));subst;lia.
Qed.

Print Assumptions through.
Print Assumptions ray.
Print Assumptions turn.
Print Assumptions probe.
