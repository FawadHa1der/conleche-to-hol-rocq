(** Downward transport of finite comparison trees. The proof uses no
    normalization assumption, even for the neutral extension case.
    Existence of trees is the remaining input to [trees_suffice]. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import RecoverTyping Subject SubjectRename StratChain
  StratUnique StratEndpoints StratReduction StrengthReduction StrengthClosed
  EmptyKernel SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

From Joint Require Import StrengthCompare Readback ReadBinders ReadSpine.

Theorem rebuild_all U :
  (forall G x y, Compare U G x y -> Rebuild U G x y) /\
  (forall G x y, CompareNeutral U G x y -> RebuildSpine U G x y).
Proof.
  apply Compare_mutind.
  - intros G x y P hp hx hy. exact (read_proof hp hx hy).
  - intros G x y p q xz yz _ ih. exact (read_shifts xz yz ih).
  - intros G u v same. exact (read_sort same).
  - intros G A B C D dom fib _ ih _ jh. exact (read_pi dom fib ih jh).
  - intros G A B C D _ ih _ jh. exact (read_lambda jh).
  - intros G A b y _ ih. exact (read_eta ih).
  - intros G x A b _ ih. exact (read_sym (read_eta (read_sym ih))).
  - intros G x y D w _ ih. exact (read_context w ih).
  - intros G i. exact read_variable.
  - intros G f g a b _ ih _ jh. exact (read_application ih jh).
Qed.

Definition TreesExist : Prop :=
  forall U H x y, VCtxWF E U H -> VIsDefEqU E U H x y -> Compare U H x y.

Theorem trees_transport : TreesExist -> DownAt.
Proof.
  intros trees U n k G H x y T wg wh w tx ty h.
  rewrite <- !vlift'_consN_skipN in h.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) w) as rename.
  pose proof (@trees _ _ _ _ wh h) as tree.
  exists T.
  exact ((proj1 (rebuild_all U) _ _ _ tree) _ _ _ _ _
    rename wg wh eq_refl eq_refl tx ty).
Qed.

Theorem trees_suffice : TreesExist -> DefEqInjectivity E.
Proof. intro trees. exact (proj2 empty_only_typed (trees_transport trees)). Qed.

Print Assumptions rebuild_all.
Print Assumptions trees_transport.
Print Assumptions trees_suffice.
