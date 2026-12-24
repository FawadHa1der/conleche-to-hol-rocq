(** A motive comparing the written index with the fibre of a computed major. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey SyncSample.
Import ListNotations.
Definition fibre x := EApp (EConst nameB [one]) x.
Definition family := SwitchKey.lam (eT one) (SwitchKey.lam (fibre (EBVar 0))
  (EPi NameAnon BDefault (fibre (EBVar 1)) (fibre (EBVar 2)))).
Definition arm b := SwitchKey.lam (tag_type b) (EBVar 0).
Definition statement b := EPi NameAnon BDefault (tag_type b) (tag_type b).
Definition gate k c j b :=
  TwinStep.call one family (arm true) (arm false) (index k c) (major j b).

Lemma arm_injective b d : arm b = arm d <-> b = d.
Proof. destruct b,d;split;try reflexivity;discriminate. Qed.

Lemma statement_injective b d : statement b = statement d <-> b = d.
Proof. destruct b,d;split;try reflexivity;discriminate. Qed.

Print Assumptions arm_injective.
Print Assumptions statement_injective.
