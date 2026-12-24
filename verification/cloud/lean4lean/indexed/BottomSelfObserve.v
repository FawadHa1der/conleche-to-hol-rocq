(** A characterization in terms of observations of the executable
    checker only. The very first non-timeout determines the validity
    of each proposed threshold. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

From Joint Require Import BottomSelfPublic BottomSelfRaw BottomSelfJoint.
From Joint Require BottomRepair.

Definition first {X} (p:nat -> result X) i :=
  p i<>Decline OutOfFuel /\ forall f, f<i -> p f=Decline OutOfFuel.

Lemma exact_first {X} (p:nat -> result X) d i y :
  (forall f, p f = if d <=? f then y else Decline OutOfFuel) ->
  y<>Decline OutOfFuel ->
  (first p i <-> i=d).
Proof.
  intros cost finish. unfold first. split.
  - intros [endpt below]. rewrite cost in endpt.
    destruct (Nat.leb_spec d i);[|contradiction].
    destruct (lt_dec d i) as [lt|];[|lia].
    specialize (below d lt). rewrite cost,Nat.leb_refl in below. contradiction.
  - intros ->. split.
    + now rewrite cost,Nat.leb_refl.
    + intros f lt. now rewrite cost,(proj2 (Nat.leb_gt d f) lt).
Qed.

Section Queries.
Variable env:environment.
Variable G:list Arrows.tree.

Definition profile a i p q n j :=
  let g:=ctx G in
  let x:=body (self a) in let y:=body (ident a) in let z:=body (fixed a) in
  first (fun f=>infer f env [] g x) i /\
  first (fun f=>defeq f env [] g x y) p /\
  first (fun f=>defeq f env [] g y x) q /\
  first (fun f=>infer f env [] g z) n /\
  first (fun f=>check_defeq f env [] g z y) j.

Lemma pair P Q R S : (P <-> R) -> (Q <-> S) -> (P /\ Q <-> R /\ S).
Proof. tauto. Qed.

Lemma measurements a i p q n j :
  profile a i p q n j <->
  i=6+L a /\ p=direct a /\ q=reverse a /\ n=bind_fuel a /\ j=repair a.
Proof.
  unfold profile. cbv zeta.
  apply pair;[eapply exact_first;[apply mismatch|discriminate]|].
  apply pair;[eapply exact_first;[intro f;exact (proj1 (both env (ctx G) a f))|discriminate]|].
  apply pair;[eapply exact_first;[intro f;exact (proj2 (both env (ctx G) a f))|discriminate]|].
  apply pair;[eapply exact_first;[apply retag|discriminate]|].
  eapply exact_first;[intro f;exact (proj1 (BottomRepair.checked env G a f))|discriminate].
Qed.

Theorem observed i p q n j :
  (exists a, profile a i p q n j) <->
  exists l r, possible l r n /\ i=6+l /\ p=Nat.max i (2+r) /\
    q=Nat.max (5+l) (3+r) /\ j=Nat.max (3+r) n.
Proof.
  split.
  - intros [a h]. rewrite measurements in h. destruct h as [-> [-> [-> [-> ->]]]].
    exists (L a),(R a). split;[apply required|repeat split].
  - intros [l [r [ok [-> [-> [-> ->]]]]]].
    apply joint in ok as [a [<- [<- <-]]]. exists a. rewrite measurements. repeat split.
Qed.

(** Three numbers suffice to recover the entire five-number profile:
    i, n and min(q,j). The hidden part of the right spine is exactly
    the portion masked by both thresholds. *)
Theorem recover a i p q n j : profile a i p q n j ->
  let z:=Nat.min q j in
  p=Nat.max i (z-1) /\ q=Nat.max (i-1) z /\ j=Nat.max n z /\
  z=Nat.max (3+R a) (Nat.min (i-1) n).
Proof.
  rewrite measurements. intros [-> [-> [-> [-> ->]]]]. cbv zeta.
  unfold direct,reverse,repair,bind_fuel. lia.
Qed.

Theorem two_tests i j :
  (exists a, first (fun f=>infer f env [] (ctx G) (body (self a))) i /\
    first (fun f=>check_defeq f env [] (ctx G) (body (fixed a)) (body (ident a))) j)
  <-> i=6 /\ j=3 \/ 7<=i /\ 4<=j /\ i<=j+66.
Proof.
  rewrite <-BottomSelfSpectrum.spectrum.
  assert (point : forall a,
    (first (fun f=>infer f env [] (ctx G) (body (self a))) i /\
     first (fun f=>check_defeq f env [] (ctx G) (body (fixed a)) (body (ident a))) j) <->
    (6+L a=i /\ repair a=j)).
  { intro a. assert (eq_sym_iff : forall x y:nat, x=y <-> y=x) by (intros;lia).
    rewrite (eq_sym_iff (6+L a) i),(eq_sym_iff (repair a) j).
    apply pair;eapply exact_first;
      [apply mismatch|discriminate|intro f;exact (proj1 (BottomRepair.checked env G a f))|discriminate]. }
  split;intros [a h];exists a;apply point;assumption.
Qed.

End Queries.

Print Assumptions exact_first.
Print Assumptions measurements.
Print Assumptions observed.
Print Assumptions recover.
Print Assumptions two_tests.
