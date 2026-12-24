(** Trees of indexed propositions. Each right turn crosses one binder. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey SyncSample.
Import ListNotations.
Definition fibre x := EApp (EConst nameB [one]) x.
Inductive tree := leaf | fork (a b:tree).
Fixpoint ty (t:tree) (x:nat -> expr) (p:nat) : expr :=
  match t with
  | leaf => x p
  | fork a b => EPi NameAnon BDefault (ty a x p) (ty b x (S p))
  end.
Definition arm t b := SwitchKey.lam (ty t (fun _ => tag_type b) 0) (EBVar 0).
Definition statement t b := ty (fork t t) (fun _ => tag_type b) 0.
Definition family t := SwitchKey.lam (eT one) (SwitchKey.lam (fibre (EBVar 0))
  (ty (fork t t) (fun p => fibre (EBVar p)) 1)).
Definition gate t k c j b :=
  TwinStep.call one (family t) (arm t true) (arm t false) (index k c) (major j b).

Fixpoint depth t :=
  match t with leaf => 0 | fork a b => S (Nat.max (depth a) (depth b)) end.
Fixpoint left_depth t :=
  match t with leaf => 0 | fork a _ => S (left_depth a) end.
Fixpoint right_depth t :=
  match t with leaf => 0 | fork _ b => S (right_depth b) end.

Definition fixed t x := ty t (fun _ => x) 0.
Definition at_tag t b := fixed t (tag_type b).
Definition at_index t k c := fixed t (fibre (index k c)).
Definition target t k c j b := EApp (EApp (family t) (index k c)) (major j b).
Definition front t :=
  EApp (EApp (EApp (EConst nameF [one]) (family t)) (arm t true)) (arm t false).
Fixpoint univ t :=
  match t with leaf => LZero | fork a b => LIMax (univ a) (univ b) end.
Definition kind t := univ (fork t t).
Definition infer_cost t k := Nat.max (Nat.max 9 (5+k)) (5+right_depth t).
Definition cmp_cost t k c d :=
  Nat.max 9 (5+k) + (if Bool.eqb c d then depth t else left_depth t).
Definition raw_cost t k c d := S (Nat.max (cmp_cost t k c d) (3+right_depth t)).

Lemma extremes t : left_depth t <= depth t /\ right_depth t <= depth t.
Proof.
  induction t as [|a [l _] b [_ r]];[now split|].
  split;apply le_n_S;[eapply Nat.le_trans;[exact l|apply Nat.le_max_l]|
    eapply Nat.le_trans;[exact r|apply Nat.le_max_r]].
Qed.

Print Assumptions extremes.
