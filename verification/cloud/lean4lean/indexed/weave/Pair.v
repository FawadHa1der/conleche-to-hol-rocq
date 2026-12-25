(** Independent definitions with compatible headers. The inner and
    outer bodies may each use their own formal argument arbitrarily. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require AfterRun BottomEntry BottomAdmit BottomCheck SpineInfer DLeafSimple.
From Front Require Import HeadStep.
From Live Require Twins.
From Least Require Domain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition rows a b d t r:=
  entry exposed Twins.c [] (paint (arr b d)) (Domain.value b r) :: Domain.rows a b t.
Definition inputs a b d t r:=
  Domain.inputs a b t ++ [submit exposed Twins.c [] (paint (arr b d)) (Domain.value b r)].
Definition query x:=call Twins.c (call Twins.z (body x)).
Definition executes a b d t r G x f:=
  exists e,check_declarations f [] (inputs a b d t r)=Accept e /\
    check f e [] (ctx G) (query x) (paint d)=Accept tt.
Definition bill a b d t r:=Nat.max (Domain.bill a b t) (Domain.bill b d r).
Definition path a b d := [SpineInfer.link Twins.c b d;SpineInfer.link Twins.z a b].
Definition charge a b d t r G x:=Nat.max (bill a b d t r)
  (BottomCheck.price (SpineInfer.cost (path a b d) G x) d).

Lemma installed a b d t r :
  find_decl Twins.z (rows a b d t r)=Some (entry exposed Twins.z [] (paint (arr a b)) (Domain.value a t)) /\
  find_decl Twins.c (rows a b d t r)=Some (entry exposed Twins.c [] (paint (arr b d)) (Domain.value b r)).
Proof. split;reflexivity. Qed.

Print Assumptions installed.
