(** Keep the dependent recursor telescope used by the executable.
    The universe parameter count is one. Only the motive level varies. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel EnvDeclTheory.
From Joint Require Import LimitDecl.
Import ListNotations.

Definition dom := VApp (B a) (VBVar 0).
Definition over t := VForallE (T a) (VForallE dom t).
Definition motive v := over (VSort v).
Definition fibre i x t := VApp (VApp (VBVar i) x) t.
Definition atL := fibre 0 (P a) (L a).
Definition atR := fibre 1 (Q a) (R a).
Definition ctx v := [atR;atL;motive v].
Definition bind v t := VLam (motive v) (VLam atL (VLam atR t)).
Definition prod v t := VForallE (motive v) (VForallE atL (VForallE atR t)).
Definition recTy v := prod v (over (fibre 4 (VBVar 1) (VBVar 0))).
Definition recVal v := val nameF (recTy v).
Definition applied := VApp (VApp (VApp (F a) (VBVar 2)) (VBVar 1)) (VBVar 0).
Definition call x t := VApp (VApp applied x) t.
Definition rule v x t j := Build_VDefEq 1
  (bind v (call x t)) (bind v (VBVar j)) (prod v (fibre 2 x t)).
Definition decl v := Build_VInductDecl 1 0
  [Build_VInductiveType bVal [lVal;rVal]] [recVal v]
  [rule v (P a) (L a) 1;rule v (Q a) (R a) 0].
Definition env v :=
  match venv_add_induct venv_empty (decl v) with Some e => e | None => venv_empty end.

Lemma added v : venv_add_induct venv_empty (decl v) = Some (env v).
Proof. reflexivity. Qed.

Print Assumptions added.
