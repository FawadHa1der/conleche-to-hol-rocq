(** Each leaf binds an element of the indexed fibre, then a predicate
    on the fibre, then applies this predicate to that element. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey SyncSample ShapeBase.
Import ListNotations.

Definition pi a b := EPi NameAnon BDefault a b.
Definition cell a z := pi a (pi (pi z (ESort LZero)) (EApp (EBVar 0) (EBVar 1))).
Definition atom p := cell (fibre (EBVar p)) (fibre (EBVar (S p))).
Definition closed x := cell x x.
Definition at_tag t b := fixed t (closed (tag_type b)).
Definition at_index t k c := fixed t (closed (fibre (index k c))).
Definition statement t b := at_tag (fork t t) b.
Definition arm t b := SwitchKey.lam (at_tag t b) (EBVar 0).
Definition family t := SwitchKey.lam (eT one) (SwitchKey.lam (fibre (EBVar 0))
  (ty (fork t t) atom 1)).
Definition gate t k c j b :=
  TwinStep.call one (family t) (arm t true) (arm t false) (index k c) (major j b).
Definition target t k c j b := EApp (EApp (family t) (index k c)) (major j b).
Definition front t :=
  EApp (EApp (EApp (EConst nameF [one]) (family t)) (arm t true)) (arm t false).

Lemma dependent a z x y : cell a z = cell x y <-> a = x /\ z = y.
Proof. unfold cell,pi. split;[intro e;now injection e|intros [-> ->];reflexivity]. Qed.

Print Assumptions dependent.
