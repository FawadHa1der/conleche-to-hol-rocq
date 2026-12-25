(** A normal open term with a single available variable reflects
    weak-head halting exactly when it is that variable. Two closed
    probes suffice: a loop and a function that returns that loop. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel PatternConfluence.
From Joint Require Import Arrows WeakHead Reduction.
From Joint Require Scott Observe.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma swap b x p : sub 0 p (sub 0 x b) =
  sub 0 (sub 0 p x) (sub 1 (lift 0 p) b) :> tm unit.
Proof.
  apply render_inj. rewrite !render_beta.
  rewrite (@render_sub b 1 _ (render p) (render_lift p 0)).
  apply vinst0_vinst0.
Qed.

Lemma step p t v : wh_step t v -> wh_step (sub 0 p t) (sub 0 p v).
Proof.
  induction 1 as [b x|f g x h ih];cbn [sub].
  - rewrite swap. apply wh_beta.
  - now apply wh_app.
Qed.

Theorem transport p t v : VRTClosure wh_step t v ->
  (wh_halts (sub 0 p t) <-> wh_halts (sub 0 p v)).
Proof.
  induction 1 as [|x y _ ih h];[reflexivity|].
  rewrite ih. apply Scott.wh_iff,step,h.
Qed.

Theorem preserve p t v : Arrows.scoped 0 p -> VRTClosure wh_step t v ->
  (wh_halts (sub 0 p t) <-> wh_halts (sub 0 p v)).
Proof. intros _. apply transport. Qed.

Definition delay:=lam tt omega.

Lemma loop t : wh_step t t -> ~wh_halts t.
Proof.
  intros self [v [reach done]].
  assert (same:v=t).
  { clear done. induction reach as [|x y _ ih h];[reflexivity|].
    subst x. exact (Observe.CBN.determ h self). }
  subst v. exact (done _ self).
Qed.

Lemma exposed f x : Arrows.scoped 1 (app f x) ->
  (forall z,~wh_step (app f x) z) ->
  exists u,wh_step (sub 0 delay (app f x)) u /\ wh_step u u.
Proof.
  induction f as [i|[] b|g ih y _] in x|-*;intros [sc _] stop.
  - cbn in sc. replace i with 0 by lia. exists omega.
    split;[exact (wh_beta omega (sub 0 delay x))|exact (wh_beta _ dup)].
  - exfalso. exact (stop _ (wh_beta b x)).
  - assert (norm:forall z,~wh_step (app g y) z).
    { intros z h. exact (stop _ (wh_app x h)). }
    destruct (ih y sc norm) as (u & go & again).
    exists (app u (sub 0 delay x)). split;now apply wh_app.
Qed.

Lemma stopped f x : Arrows.scoped 1 (app f x) ->
  (forall z,~wh_step (app f x) z) -> ~wh_halts (sub 0 delay (app f x)).
Proof.
  intros sc norm. destruct (@exposed f x sc norm) as (u & go & again).
  rewrite (Scott.wh_iff go). now apply loop.
Qed.

Lemma lambda b : wh_halts (lam tt b).
Proof. exists (lam tt b). split;[exact VRTC_rfl|intros z h;inversion h]. Qed.

Definition passes v:=~wh_halts (sub 0 omega v) /\ wh_halts (sub 0 delay v).

Theorem two v : Arrows.scoped 1 v -> (forall z,~wh_step v z) ->
  (passes v <-> v=var 0).
Proof.
  intros sc stop. split.
  - intros [no yes]. destruct v as [i|[] b|f x].
    + cbn in sc. now replace i with 0 by lia.
    + exfalso. apply no. apply lambda.
    + exfalso. exact (@stopped f x sc stop yes).
  - intros ->. exact (conj Scott.omega_never (lambda omega)).
Qed.

Theorem reflects v : Arrows.scoped 1 v -> (forall z,~wh_step v z) ->
  ((forall p:tm unit, Arrows.scoped 0 p -> (wh_halts (sub 0 p v) <-> wh_halts p)) <-> v=var 0).
Proof.
  intros sc norm. split;[|intros -> p _;reflexivity].
  intro all. apply (proj1 (@two v sc norm)). unfold passes.
  rewrite (all omega),(all delay) by (cbn;repeat split;lia).
  exact (conj Scott.omega_never (lambda omega)).
Qed.

Theorem tests t v : VRTClosure wh_step t v -> Arrows.scoped 1 v ->
  (forall z,~wh_step v z) ->
  ((forall p:tm unit, Arrows.scoped 0 p -> (wh_halts (sub 0 p t) <-> wh_halts p)) <-> passes t).
Proof.
  intros reach sc norm. unfold passes.
  rewrite (@transport omega t v reach),(@transport delay t v reach).
  change ((forall p, Arrows.scoped 0 p -> (wh_halts (sub 0 p t) <-> wh_halts p)) <-> passes v).
  rewrite (@two v sc norm),<-(@reflects v sc norm).
  split;intros all p ok;specialize (all p ok);now rewrite (@transport p t v reach) in *.
Qed.

Print Assumptions swap.
Print Assumptions step.
Print Assumptions transport.
Print Assumptions preserve.
Print Assumptions loop.
Print Assumptions exposed.
Print Assumptions stopped.
Print Assumptions lambda.
Print Assumptions two.
Print Assumptions reflects.
Print Assumptions tests.
