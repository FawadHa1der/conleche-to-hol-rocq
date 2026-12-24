(** A nonempty indexed inductive history with two nullary constructors
    and a curried observer. Its result T(u+1) is itself polymorphic
    in a result type and two alternatives. *)
From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory Inductive.
From Joint Require Import GenericRank.
Import ListNotations.

Definition nameB := NameNum NameAnon 70%N.
Definition nameL := NameNum NameAnon 71%N.
Definition nameR := NameNum NameAnon 72%N.
Definition nameF := rec_name nameB.
Definition a := VLParam 0.
Definition T := projection_type.
Definition P u := projection u 1.
Definition Q u := projection u 0.
Definition B u := VConst nameB [u].
Definition L u := VConst nameL [u].
Definition R u := VConst nameR [u].
Definition F u := VConst nameF [u].
Definition bTy u := VForallE (T u) (VSort VLZero).
Definition lTy u := VApp (B u) (P u).
Definition rTy u := VApp (B u) (Q u).
Definition fTy u := VForallE (T u) (VForallE (VApp (B u) (VBVar 0)) (T (VLSucc u))).
Definition val n ty := Build_VConstVal (Build_VConstant 1 ty) n.
Definition bVal := val nameB (bTy a).
Definition lVal := val nameL (lTy a).
Definition rVal := val nameR (rTy a).
Definition fVal := val nameF (fTy a).
Definition call u i t := VApp (VApp (F u) i) t.
Definition left := Build_VDefEq 1 (call a (P a) (L a)) (P (VLSucc a)) (T (VLSucc a)).
Definition right := Build_VDefEq 1 (call a (Q a) (R a)) (Q (VLSucc a)) (T (VLSucc a)).
Definition decl := Build_VInductDecl 1 0
  [Build_VInductiveType bVal [lVal;rVal]] [fVal] [left;right].
Definition E := match venv_add_induct venv_empty decl with Some e => e | None => venv_empty end.

Lemma added : venv_add_induct venv_empty decl = Some E.
Proof. reflexivity. Qed.

Print Assumptions added.
