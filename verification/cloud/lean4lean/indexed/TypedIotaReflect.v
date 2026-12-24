(** A pure index need not be retyped separately in the empty theory.
    The interpreted family already supplies that derivation. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation Inductive.
From Joint Require Import WeakHead PureMoreTransport IndexedDecl IndexedHistory
  IndexedExtension IndexMismatch Interpret Injectivity TypedIota TypedIotaExact TypedIotaPure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma recover_prop {E U v W P} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl false U v) = Some E ->
  constant_free P -> VHasType E W [] P prop -> VHasType venv_empty W [] P prop.
Proof.
  intros w add free ty.
  pose proof (VHasType_app (tb (proj1 (IndexedHistory.signature add)) []) ty) as app.
  destruct (drop_rec w add free free (ex_intro _ _ app)) as [T h].
  pose proof (@interpret_judgment _ closed_model _ _ VEnvWF_empty model_ok
    (fun df e => False_rect _ e) W [] _ _ _ h) as image.
  cbn [interpret] in image. rewrite (interpret_free model free) in image.
  exact (proj1 (argument VEnvWF_empty empty_injectivity (G:=[]) (U:=W) I
    (VHasType_lam (VHasType_sort _ _ _ VLZero I) (arrow_ok W [])) image)).
Qed.

Theorem pure_indices {E U v M m i p T} :
  venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  constant_free i -> constant_free p ->
  VHasType E U [] (direct v M m i (VApp C p)) T ->
  VIsDefEq E U [] (direct v M m i (VApp C p)) (VApp m p) T.
Proof.
  intros add qi qp ty. assert (w : vlevel_wf 1 (VLParam 0)) by exact (le_n 1).
  pose proof (VEnvDeclsWF_to_VEnvWF (IndexedHistory.history w add)) as wf.
  pose proof (indexed_injective w add) as inj.
  destruct (IndexedHistory.signature add) as [base f].
  assert (h : have E).
  { split;[exact base|]. split;[exact f|]. apply (addInduct_iotas add). now left. }
  destruct (required wf inj h (U:=U) (G:=[]) I ty) as (hi & hp & _).
  exact (pure_call add qi qp (recover_prop w add qi hi) (recover_prop w add qp hp) ty).
Qed.

Print Assumptions recover_prop.
Print Assumptions pure_indices.
