(** For comparison with rank zero, coverage of individual variables
    suffices. They need not be positive at the same point. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition detects U d (tests:list (list nat)) :=
  (0 < d -> tests <> []) /\
  (forall i, i < U -> exists xs, In xs tests /\ 0 < nth i xs 0).

Definition adequate U d (tests:list (list nat)) :=
  forall u, vlevel_wf U u -> depth u <= d ->
    (forall xs, In xs tests -> vlevel_eval xs u = 0) -> vlevel_equiv u VLZero.

Lemma zero_imax a b : vlevel_imax_nat a b = 0 <-> b = 0.
Proof. unfold vlevel_imax_nat. destruct b;lia. Qed.

Theorem coverage U d tests : adequate U d tests <-> detects U d tests.
Proof.
  split.
  - intro all. split.
    + intros pos nil. subst tests.
      pose proof (@all (VLSucc VLZero) I pos (fun xs m => False_rect _ m) []) as bad.
      discriminate.
    + intros i k.
      destruct (find (fun xs => 0 <? nth i xs 0) tests) as [xs|] eqn:f.
      * apply find_some in f as [mem p]. apply Nat.ltb_lt in p. now exists xs.
      * assert (eq : vlevel_equiv (VLParam i) VLZero).
        { apply all;[exact k|apply Nat.le_0_l|].
          intros xs m. pose proof (find_none _ _ f xs m) as e.
          apply Nat.ltb_ge in e. cbn [vlevel_eval]. lia. }
        specialize (eq (repeat 1 U)). cbn [vlevel_eval] in eq.
        rewrite (nth_indep _ _ 1 ltac:(rewrite repeat_length;exact k)),nth_repeat in eq.
        discriminate.
  - intros [nonempty all] u. induction u as [|u ih|u ih v jh|u ih v jh|i];
      cbn [vlevel_wf depth];intros wf cap zero ys;cbn [vlevel_eval] in *.
    + reflexivity.
    + destruct tests as [|xs tests];[exact (False_rect _ (nonempty ltac:(lia) eq_refl))|].
      discriminate (zero xs (or_introl eq_refl)).
    + destruct wf as [wu wv].
      rewrite (ih wu ltac:(lia) ltac:(intros xs m;specialize (zero xs m);lia) ys).
      rewrite (jh wv ltac:(lia) ltac:(intros xs m;specialize (zero xs m);lia) ys).
      reflexivity.
    + apply zero_imax. apply jh;[exact (proj2 wf)|lia|].
      intros xs m. exact (proj1 (zero_imax _ _) (zero xs m)).
    + destruct (all i wf) as [xs [m p]]. specialize (zero xs m). lia.
Qed.

Definition probes U d := if U + d =? 0 then [] else [repeat 1 U].
Definition cost U d := if U + d =? 0 then 0 else 1.

Theorem tight U d : adequate U d (probes U d) /\ length (probes U d) = cost U d /\
    forall tests, adequate U d tests -> cost U d <= length tests.
Proof.
  unfold probes,cost. split.
  - apply coverage. split.
    + intro p. destruct (Nat.eqb_spec (U+d) 0);[lia|discriminate].
    + intros i k. exists (repeat 1 U). split.
      * destruct (Nat.eqb_spec (U+d) 0);[lia|now left].
      * rewrite (nth_indep _ _ 1 ltac:(rewrite repeat_length;exact k)),nth_repeat. lia.
  - split;[destruct (U+d =? 0);reflexivity|]. intros tests a. apply coverage in a as [b c].
    destruct (Nat.eqb_spec (U+d) 0);[lia|].
    destruct tests;[|cbn;lia].
    destruct U;[exfalso;apply b;[lia|reflexivity]|].
    destruct (c 0 ltac:(lia)) as [xs [bad _]]. contradiction.
Qed.

Example dispersed : adequate 2 5 [[0;1];[1;0]] /\ ~ adequate 2 5 [[0;1];[0;8]].
Proof.
  rewrite !coverage. split.
  - split;[discriminate|]. intros [|[|i]] k;[exists [1;0]|exists [0;1]|lia];cbn;auto.
  - intros [_ all]. destruct (all 0 ltac:(lia)) as [xs [[<-|[<-|[]]] p]];cbn in p;lia.
Qed.

Print Assumptions zero_imax.
Print Assumptions coverage.
Print Assumptions tight.
Print Assumptions dispersed.
