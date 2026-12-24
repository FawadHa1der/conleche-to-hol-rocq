(** Above the maximum motive depth the crossing set is a final segment.
    Pin its first point constructively, including when the segment is empty. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition lower d x := match x with 0 => 0 | S i => S (i-d) end.

Lemma lowered d xs e :
  let a := vlevel_eval xs e in
  let z := vlevel_eval (map (lower d) xs) e in
  (a = 0 <-> z = 0) /\ a <= z + d /\
  (S (depth e) < z -> z + d <= a).
Proof.
  induction e as [|e ih|e ih v jh|e ih w jh|i]; cbn [depth vlevel_eval] in *; try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval (map _ _) w), (vlevel_eval xs w); lia.
  - rewrite map_zero by reflexivity. unfold lower. destruct (nth i xs 0); lia.
Qed.

Lemma leap_lower u v b xs d : S (depth u) <= b -> leap u v (b+d) xs ->
  leap u v b (map (lower d) xs).
Proof.
  pose proof (lowered d xs u). pose proof (lowered d xs v). unfold leap. cbv zeta in *. lia.
Qed.

Definition boundary (J:ranks) (rs:list entry) :=
  Nat.max (limit rs)
    (list_max (map (fun r => S (depth (J (fst r)))) rs)).

Lemma from_above J rs b : boundary J rs <= b -> crosses J rs b ->
  crosses J rs (boundary J rs).
Proof.
  intros h [n [v [xs [m t]]]].
  exists n,v,(map (lower (b-boundary J rs)) xs). split; [exact m|].
  apply leap_lower.
  - unfold boundary. eapply Nat.le_trans; [|apply Nat.le_max_r].
    match goal with |- _ <= list_max ?ls =>
      pose proof (proj1 (list_max_le ls _) (le_n _)) as ok end.
    rewrite Forall_forall in ok. apply ok. apply in_map_iff.
    exists (n,v). now split.
  - now replace (boundary J rs + (b - boundary J rs)) with b by lia.
Qed.

Section First.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Lemma first d : (forall b, limit rs <= b <= limit rs+d -> ~ crosses J rs b) \/
  exists k, limit rs <= k /\ crosses J rs k /\
            forall b, limit rs <= b -> crosses J rs b -> k <= b.
Proof.
  induction d as [|d ih].
  - destruct (crossb J K rs (limit rs)) eqn:e.
    + right. exists (limit rs). split; [lia|]. split; [now apply (cross_spec ok)|lia].
    + left. intros b h t. apply (cross_spec ok) in t. replace b with (limit rs) in t by lia. congruence.
  - destruct ih as [no|yes]; [|now right].
    destruct (crossb J K rs (limit rs+S d)) eqn:e.
    + right. exists (limit rs+S d). split; [lia|]. split; [now apply (cross_spec ok)|].
      intros b h t. destruct (le_dec (limit rs+S d) b); [assumption|].
      exfalso. exact (no b ltac:(lia) t).
    + left. intros b h t. destruct (le_dec b (limit rs+d)).
      * exact (no b ltac:(lia) t).
      * apply (cross_spec ok) in t. replace b with (limit rs+S d) in t by lia. congruence.
Qed.

Theorem tail :
  (forall b, limit rs <= b -> ~ crosses J rs b) \/
  exists k, limit rs <= k /\ crosses J rs k /\
    forall b, limit rs <= b -> crosses J rs b -> k <= b.
Proof.
  destruct (first (boundary J rs)) as [no|yes]; [|now right].
  left. intros b h t. destruct (le_dec b (boundary J rs)).
  - exact (no b ltac:(lia) t).
  - apply (no (boundary J rs)); [unfold boundary;lia|].
    exact (@from_above J rs b ltac:(lia) t).
Qed.
End First.

Print Assumptions lowered.
Print Assumptions leap_lower.
Print Assumptions from_above.
Print Assumptions first.
Print Assumptions tail.
