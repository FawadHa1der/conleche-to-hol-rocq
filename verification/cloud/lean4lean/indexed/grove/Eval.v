(** Full public behavior for every finite numeral application tree,
    including the case where all occurrences of D become unreachable. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Weave Require Pair Dispatch Iter Prefix.
From Weave Require Import Witness.
From Chord Require Action Execute.
From Grove Require Admit Erase Logical.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition table x:=Execute.install (top x).
Definition depth x:=match Erase.cost x with
  | Erase.silent h=>h+2
  | Erase.active h=>h+3
  end.
Definition rounds x:=uses x+2.

Lemma silent x h mode ps g f m p :
  Prefix.trace h (body (top x)) (body id) ->
  run_whnf_rounds m (step mode (table x) ps g (Nat.pred f)) (Pair.query p)=
    if (2<=?m) && (h+2<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  intro tr. unfold Pair.query,table,Execute.install.
  rewrite (@Dispatch.rounds b op b Iter.pass (top x) _ mode ps g
    (Pair.installed b op b Iter.pass (top x)) m f h _ (body p) tr (Admit.scope x)).
  unfold Dispatch.dispatch. destruct m as [|[|m]];try now destruct (2<=?f).
  change (Dispatch.decision b Iter.pass h (body id) (Nat.pred f) (body p)) with
    (if h+1<=?Nat.pred f then Accept (WhnfDone (body id)) else Decline OutOfFuel).
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (h+1) (Nat.pred f)),(Nat.leb_spec (h+2) f);
    try lia;reflexivity.
Qed.

Theorem evaluate x mode ps g f m p :
  run_whnf_rounds m (step mode (table x) ps g (Nat.pred f)) (Pair.query p)=
    if (rounds x<=?m) && (depth x<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  unfold rounds,depth. pose proof (Erase.cases x) as result.
  destruct (Erase.cost x) as [h|h].
  - destruct result as [no tr]. rewrite no. exact (@silent x h mode ps g f m p tr).
  - exact (@Execute.rounds (term x) h (uses x) mode ps g f m (body p) result (Admit.scope x)).
Qed.

Theorem method x mode ps g f p :
  whnf_method (checker_mode mode f (table x) ps) g (Pair.query p)=
    if (rounds x<=?whnf_round_limit mode) && (depth x<=?f)
    then Accept (body id) else Decline OutOfFuel.
Proof.
  destruct f as [|f].
  - assert (lt:0<depth x) by (unfold depth;destruct (Erase.cost x);lia).
    now rewrite (proj2 (Nat.leb_gt _ _) lt),andb_false_r.
  - exact (evaluate x mode ps g (S f) (whnf_round_limit mode) p).
Qed.

Theorem public x ps g f p :
  whnf f (table x) ps g (Pair.query p)=
    if (rounds x<=?whnf_round_limit NormalReduction) && (depth x<=?f)
    then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite <-(method x NormalReduction ps g f p).
  destruct f as [|f];[reflexivity|]. change (Pair.query p) with (wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Theorem positive x mode ps g f m p : valid 1 x ->
  run_whnf_rounds m (step mode (table x) ps g (Nat.pred f)) (Pair.query p)=
    if (rounds x<=?m) && (Logical.direct x+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  intro pos. exact (@Execute.rounds _ _ _ mode ps g f m (body p)
    (Logical.positive x pos) (Admit.scope x)).
Qed.

Theorem compatible x : valid 1 x -> depth x=Logical.direct x+3.
Proof.
  intro pos.
  assert (same:forall f,(if depth x<=?f then Accept (body id) else Decline OutOfFuel)=
      (if Logical.direct x+3<=?f then Accept (body id) else Decline OutOfFuel)).
  { intro f. pose proof (positive x NormalReduction [] empty_context f (rounds x) id pos) as eq.
    now rewrite evaluate,Nat.leb_refl in eq. }
  pose proof (same (depth x)) as one. pose proof (same (Logical.direct x+3)) as two.
  rewrite Nat.leb_refl in one,two.
  destruct (Nat.leb_spec (depth x) (Logical.direct x+3)),
    (Nat.leb_spec (Logical.direct x+3) (depth x));try discriminate;lia.
Qed.

Print Assumptions silent.
Print Assumptions evaluate.
Print Assumptions method.
Print Assumptions public.
Print Assumptions positive.
Print Assumptions compatible.
