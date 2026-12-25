(** A single ordinary declaration. Both the argument tree and the
    result tree vary, independently of the stored body. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require AfterRun BottomEntry BottomAdmit DLeafSimple DLeafDecide AtomProof.
From Live Require Twins.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition value a t:=ELam NameAnon BDefault (paint a) (body t).
Definition rows a u t:=[entry exposed Twins.z [] (paint (arr a u)) (value a t)].
Definition inputs a u t:=[submit exposed Twins.z [] (paint (arr a u)) (value a t)].
Definition bill a u t:=BottomAdmit.budget exposed (Arrows.lam a t) (arr a u).

Lemma inside a u t :
  DLeafDecide.synth bit [] (Arrows.lam a t)=Some (DLeafSimple.classify bit (arr a u)) <->
  typed (DLeafSimple.compatible bit) [a] t u.
Proof.
  cbn [DLeafDecide.synth DLeafSimple.classify].
  split.
  - destruct (DLeafDecide.synth bit [a] t) as [r|] eqn:ok;[|discriminate].
    intro eq. injection eq as ->. exact (AtomProof.of_synth ok).
  - intros ty. now rewrite (DLeafDecide.computes ty).
Qed.

Theorem public a u t f out :
  check_declarations f [] (inputs a u t)=Accept out <->
    bill a u t<=f /\ typed (DLeafSimple.compatible bit) [a] t u /\ out=rows a u t.
Proof.
  change (check_declarations f [] ([]++[submit exposed Twins.z [] (paint (arr a u)) (value a t)])=Accept out
    <-> bill a u t<=f /\ typed (DLeafSimple.compatible bit) [a] t u /\ out=rows a u t).
  rewrite AfterRun.snoc. unfold rows,value. rewrite <-BottomView.lambda. split.
  - intros (e & start & ins). injection start as <-.
    now rewrite BottomEntry.value_ok,inside in ins by discriminate || reflexivity.
  - intros ok. exists []. split;[reflexivity|].
    now rewrite BottomEntry.value_ok,inside by discriminate || reflexivity.
Qed.

Theorem admitted a u t f :
  check_declarations f [] (inputs a u t)=Accept (rows a u t) <->
    bill a u t<=f /\ typed (DLeafSimple.compatible bit) [a] t u.
Proof. rewrite public. tauto. Qed.

Print Assumptions inside.
Print Assumptions public.
Print Assumptions admitted.
