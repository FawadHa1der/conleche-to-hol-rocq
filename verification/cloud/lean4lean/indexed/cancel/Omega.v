(** A polymorphic axiom for a structurally certified predecessor.
    The ordinary admission API admits arbitrary well-formed axioms.
    This one postulates an inhabitant at every universe and is
    logically inconsistent. Structural certification does not require
    consistency. *)
From Cancel Require Export Fresh.
From Stdlib Require Import NArith.
From LeanPort Require Import Syntax EnvDeclTheory.
From Joint Require Export StrengthReduction.
From Reach Require Retract Read.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition key := NameNum NameAnon 71%N.
Definition sig := Build_VConstant 1 (bottom_at (VLParam 0)).
Definition E :=
  match venv_add_const model key sig with
  | Some v => v
  | None => venv_empty
  end.

Lemma add : venv_add_const model key sig = Some E.
Proof. reflexivity. Qed.

Lemma validity : VConstantWF model sig.
Proof.
  split; [exact (bottom_type model 1 (VLParam 0) [] (Nat.lt_0_succ 0))|].
  split; [exact I|exact (Nat.lt_0_succ 0)].
Qed.

Definition ax := VDAxiom (Build_VConstVal sig key).

Theorem history : VEnvDeclsWF (ax::Read.trace) E.
Proof.
  exact (VEnvDeclsWF_decl (@VDeclWF_axiom model E (Build_VConstVal sig key)
    validity add) Positive.history).
Qed.

Theorem wf : VEnvWF E.
Proof. exact (VEnvDeclsWF_to_VEnvWF history). Qed.

Print Assumptions add.
Print Assumptions validity.
Print Assumptions history.
Print Assumptions wf.
