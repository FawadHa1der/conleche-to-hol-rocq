(** An exponential number of rounds in a linear body.
    A pending tail of height n contains 2^n - 1 further calls.
    The counter for depth is refreshed at each delta. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Least Require Domain.
From Weave Require Pair Dispatch Iter Square Stretch.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition table n := Pair.rows b op b Iter.pass (Square.top n).
Definition state x y := Stretch.open_at x (instantiate (body y) (call Twins.z x)).

Section Walk.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (x:expr).
Hypothesis hit:find_decl Twins.z env=
  Some (entry exposed Twins.z [] (paint (arr b op)) (Domain.value b Iter.pass)).
Variable f:nat.
Local Abbreviation run m y := (run_whnf_rounds m (step mode env ps g f) (state x y)).

Lemma advance n y m : n+2<=f ->
  run (S m) (Arrows.app (Square.power n) y)=run m (Square.tail n y).
Proof.
  intro le. cbn [run_whnf_rounds]. unfold state.
  now rewrite (@Stretch.next mode env ps g x n _ _ f hit (Square.trace n y) le).
Qed.

Lemma tail n y m : n+2<=f ->
  run m (Square.tail n y)=
    if 2^n<=?m then run (S m-2^n) y else Decline OutOfFuel.
Proof.
  induction n as [|n ih] in y,m|-*;intro le.
  - destruct m as [|m];[reflexivity|]. reflexivity.
  - cbn [Square.tail]. rewrite Nat.pow_succ_r',ih by lia.
    destruct (Nat.leb_spec (2^n) m) as [room|short].
    + replace (S m-2^n) with (S (m-2^n)) by lia.
      rewrite advance,ih by lia. destruct (Nat.leb_spec (2^n) (m-2^n)),
        (Nat.leb_spec (2*2^n) m);try lia;[|reflexivity].
      now replace (S (m-2^n)-2^n) with (S m-2*2^n) by lia.
    + now rewrite (proj2 (Nat.leb_gt (2*2^n) m) ltac:(lia)).
Qed.

Lemma finish n m : n+2<=f ->
  run m (Square.tail n id)=
  if 2^n<=?m then Accept (body id) else Decline OutOfFuel.
Proof.
  intro le. rewrite tail by assumption.
  destruct (Nat.leb_spec (2^n) m);[|reflexivity].
  replace (S m-2^n) with (S (m-2^n)) by lia. cbn [run_whnf_rounds].
  change (state x id) with (Stretch.open_at x (body id)).
  now rewrite (@Stretch.last mode env ps g x f ltac:(lia)).
Qed.
End Walk.

Section Program.
Variables (n:nat) (mode:reduction_mode) (ps:list name) (g:context).
Local Abbreviation env:=(table n).

Lemma choose f x :
  Dispatch.decision b Iter.pass n (body (Arrows.app (var 0) (Square.tail n id))) f x=
  if n+2<=?f then Accept (WhnfContinue (state x (Square.tail n id))) else Decline OutOfFuel.
Proof. exact (@Dispatch.neutral b Iter.pass n f x [body (Square.tail n id)]). Qed.

Theorem rounds f m x :
  run_whnf_rounds m (step mode env ps g (Nat.pred f)) (call Twins.c (call Twins.z x))=
  if (2^n+2<=?m) && (n+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  pose proof (Pair.installed b op b Iter.pass (Square.top n)) as hit.
  rewrite (@Dispatch.rounds b op b Iter.pass (Square.top n) env mode ps g hit m f n _ x
    (Square.trace n id) (Square.scope n)).
  unfold Dispatch.dispatch. destruct m as [|[|m]].
  - rewrite (proj2 (Nat.leb_gt (2^n+2) 0) ltac:(lia)). now destruct (2<=?f).
  - rewrite (proj2 (Nat.leb_gt (2^n+2) 1) ltac:(lia)). now destruct (2<=?f).
  - rewrite choose. destruct (Nat.leb_spec (n+3) f) as [le|lt].
    + rewrite (proj2 (Nat.leb_le 2 f) ltac:(lia)),andb_true_r.
      assert (fuel:n+2<=Nat.pred f) by lia.
      rewrite (proj2 (Nat.leb_le _ _) fuel). cbn [bind].
      rewrite (@finish mode env ps g x (proj1 hit) _ n m fuel).
      now replace (2^n+2) with (S (S (2^n))) by lia.
    + rewrite andb_false_r,(proj2 (Nat.leb_gt (n+2) (Nat.pred f)) ltac:(lia)).
      now destruct (2<=?f).
Qed.

Theorem method f p :
  whnf_method (checker_mode mode f env ps) g (Pair.query p)=
  if (2^n+2<=?whnf_round_limit mode) && (n+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  destruct f;[rewrite (proj2 (Nat.leb_gt (n+3) 0) ltac:(lia)),andb_false_r;reflexivity|].
  exact (rounds (S f) (whnf_round_limit mode) (body p)).
Qed.
End Program.

Theorem public n ps g f p :
  whnf f (table n) ps g (Pair.query p)=
  if (2^n+2<=?whnf_round_limit NormalReduction) && (n+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite <-(@method n NormalReduction ps g f p).
  destruct f as [|f];[reflexivity|]. change (Pair.query p) with (wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Print Assumptions advance.
Print Assumptions tail.
Print Assumptions finish.
Print Assumptions choose.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
