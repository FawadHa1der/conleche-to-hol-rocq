(** The public inference theorem loses its conclusion without its
    oracle premise. All its other hypotheses hold literally. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory InferSoundness.
From Joint Require Import PrefixMatchRead PrefixMatch MotiveDeclHistory.
From FibreCheck Require Origin.
From Reach Require Import Probe Positive Read Oracle.
From Reach Require Header.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition reply := ESort (LIMax one (LIMax three two)).
Definition translated := VSort (VLIMax u1 (VLIMax u3 u2)).

Theorem concrete :
  infer 12 base [] empty_context Header.type1 = Accept reply /\
  trE [] Header.type1 = Some Header.ty /\ trE [] reply = Some translated.
Proof. repeat split; reflexivity. Qed.

Theorem lost :
  ~exists T, trE [] reply = Some T /\ VHasType model 0 [] Header.ty T.
Proof.
  intros (T&eq&h). rewrite (proj2 (proj2 concrete)) in eq.
  injection eq as <-. apply Header.invalid. exists (VLIMax u1 (VLIMax u3 u2)). exact h.
Qed.

Theorem witness :
  Origin.reachable base /\ scan base = Some trace /\ VEnvDeclsWF trace model /\
  KernelEnvSyntacticBridge base model /\
  TrBCtx [] (bound_context empty_context) [] /\ VCtxWF model 0 [] /\
  infer 12 base [] empty_context Header.type1 = Accept reply /\
  trE [] Header.type1 = Some Header.ty /\
  ~exists T, trE [] reply = Some T /\ VHasType model 0 [] Header.ty T.
Proof.
  exact (conj reachable_base (conj (proj1 base_read) (conj Positive.history
    (conj exact_bridge (conj (TrBCtx_nil []) (conj I
      (conj (proj1 concrete) (conj (proj1 (proj2 concrete)) lost)))))))).
Qed.

(** The method record one level down already fails by the original
    inference theorem. *)
Theorem inner : ~MethodsSound model [] (checker 11 base []).
Proof.
  intro methods. apply lost.
  exact (@infer_step_sound base model [] (checker 11 base []) 11
    exact_bridge methods Header.type1 empty_context [] reply Header.ty
    (TrBCtx_nil []) I (proj1 concrete) (proj1 (proj2 concrete))).
Qed.

Print Assumptions concrete.
Print Assumptions lost.
Print Assumptions witness.
Print Assumptions inner.
