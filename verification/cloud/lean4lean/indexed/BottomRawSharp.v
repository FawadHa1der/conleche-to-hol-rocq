(** The one-unit path loss for bottom-labelled types is attained at
    every fuel >= 3 by closed programs. The two endpoints differ by
    an identity redex below the lambdas, the middle program puts its
    redex outside. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.
From Joint Require Import BottomRaw.
From Joint Require Import BottomRawBound.
From Joint Require BottomRawChain.

Definition base := Arrows.leaf 0.
Fixpoint tower d := match d with 0 => base | S n => arr base (tower n) end.
Definition delay (a:Arrows.tree) t := Arrows.app (Arrows.lam a (var 0)) t.
Fixpoint arm d (wrapped:bool) :=
  match d with
  | 0 => if wrapped then delay base (var 0) else var 0
  | S n => Arrows.lam base (arm n wrapped)
  end.
Definition middle d := delay (tower d) (arm d false).

Lemma unit : self base=1.
Proof. apply compressed. change (3<=256). lia. Qed.

Lemma right d : spine (tower d)=d.
Proof. induction d;[reflexivity|]. change (S (spine (tower d))=S d). now rewrite IHd. Qed.

Lemma cheap d : self (tower d)<=S d.
Proof.
  induction d as [|d ih];[change (self base<=1);rewrite unit;lia|].
  destruct (le_dec (weight (tower (S d))) 256) as [tiny|big].
  - rewrite (@compressed _ tiny). lia.
  - change (self (arr base (tower d))<=S (S d)).
    change (~ weight (arr base (tower d))<=256) in big. rewrite missed by lia. rewrite unit. lia.
Qed.

Lemma fee d : 1<=d -> S (fallback (tower d))=d+2.
Proof.
  intro le. pose proof (cheap d) as low. pose proof (right d) as r.
  unfold spine in r. unfold self in low. unfold fallback. lia.
Qed.

Lemma diff d : body (arm d false)<>body (arm d true).
Proof.
  induction d;[discriminate|]. cbn [arm]. rewrite !BottomView.lambda. congruence.
Qed.

Lemma direct d : price (arm d false) (arm d true) (tower d)=d+3.
Proof.
  induction d as [|d ih];rewrite BottomRawChain.price_step.
  - change (S (Nat.max 2 (Nat.max 1 (self base)))=3). now rewrite unit.
  - destruct (core_alpha_eq _ _) eqn:fast.
    + exfalso. apply (@diff (S d)),BottomRawChain.shortcut,fast.
    + change (S (Nat.max (self base) (price (arm d false) (arm d true) (tower d)))=S d+3).
      rewrite unit,ih. lia.
Qed.

Lemma left_leg d : 1<=d -> price (arm d false) (middle d) (tower d)=d+2.
Proof.
  intro le. destruct d as [|d];[lia|]. rewrite BottomRawChain.price_step.
  exact (@fee (S d) le).
Qed.

Lemma right_leg d : 1<=d -> price (middle d) (arm d true) (tower d)=d+2.
Proof.
  intro le. destruct d as [|d];[lia|]. rewrite BottomRawChain.price_step.
  exact (@fee (S d) le).
Qed.

Lemma identity G t a : typed (compatible bit) G t a ->
  typed (compatible bit) G (delay a t) a.
Proof.
  intro ok. eapply Arrows.elimT;[|exact ok]. apply introT,Arrows.lookup. reflexivity.
Qed.

Lemma typed_arm d G c : (d=0 -> nth_error G 0=Some base) ->
  typed (compatible bit) G (arm d c) (tower d).
Proof.
  revert G. induction d as [|d ih];intros G at_zero.
  - destruct c;[apply identity|];apply Arrows.lookup,at_zero;reflexivity.
  - apply introT,ih. reflexivity.
Qed.

Theorem sharp env f : 3<=f ->
  exists t u v a, BottomRawChain.walk env [] a f t [u] v /\
    defeq f env [] (ctx []) (body t) (body v)=Decline OutOfFuel /\
    defeq (S f) env [] (ctx []) (body t) (body v)=Accept true.
Proof.
  intro enough. pose (d:=f-2). assert (pos : 1<=d) by (unfold d;lia).
  exists (arm d false),(middle d),(arm d true),(tower d).
  pose proof (@typed_arm d [] false ltac:(intro;lia)) as lt.
  pose proof (@typed_arm d [] true ltac:(intro;lia)) as rt.
  pose proof (identity lt) as mt. fold (middle d) in mt.
  assert (path : BottomRawChain.walk env [] (tower d) f (arm d false) [middle d] (arm d true)).
  { split.
    - split;[assumption|]. split;[assumption|].
      rewrite (@BottomRaw.public env _ _ _ _ _ lt mt),(@left_leg d pos).
      now rewrite (proj2 (Nat.leb_le (d+2) f) ltac:(unfold d;lia)).
    - split;[assumption|]. split;[assumption|].
      rewrite (@BottomRaw.public env _ _ _ _ _ mt rt),(@right_leg d pos).
      now rewrite (proj2 (Nat.leb_le (d+2) f) ltac:(unfold d;lia)). }
  split;[exact path|]. split;[|apply (BottomRawChain.path path)].
  rewrite (@BottomRaw.public env _ _ _ _ _ lt rt),direct.
  now rewrite (proj2 (Nat.leb_gt (d+3) f) ltac:(unfold d;lia)).
Qed.

Print Assumptions cheap.
Print Assumptions fee.
Print Assumptions direct.
Print Assumptions left_leg.
Print Assumptions right_leg.
Print Assumptions typed_arm.
Print Assumptions sharp.
