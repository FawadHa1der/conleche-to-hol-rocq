(** The generated size is safe in all three cases, including when
    extending a nonempty declaration prefix. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import PureMoreTrace BlockWeakening Singleton IndexedProject
  HiddenProject IndexedExtension SingletonCases HiddenDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition proposal s (large:bool) := block_at s
  (if large then 1 else 0) (if large then VLParam 0 else VLZero).
Definition output s := proposal s (displayed s).
Definition project_block ds :=
  match IndexedProject.project ds with
  | Some d => Some d
  | None => project_hidden ds
  end.

Lemma read_proposal s large :
  project_block [recAt s large; constructor_at s; family s] = Some (proposal s large).
Proof. destruct s, large; reflexivity. Qed.

Theorem read_generated s : project_block (block s) = Some (output s).
Proof. apply read_proposal. Qed.

Lemma wf_generated s : VInductDeclWF venv_empty (output s).
Proof.
  apply valid_block. destruct s; cbn; auto.
Qed.

Lemma hidden_schedule A E :
  VEnvWF A -> venv_add_induct A (output Hidden) = Some E ->
  Scheduled A (VDInduct (output Hidden)).
Proof.
  intros wf add.
  pose proof (independent_block (wf_generated Hidden) add) as ok.
  pose proof (@VDeclWF_induct A E _ ok add) as step.
  apply (derivable_schedule step eq_refl).
  apply (proof_equations_ok wf step).
  intros M N P a b c df [<-|[]].
  pose proof (venv_add_const_vals_ordered c) as ord.
  assert (h : HiddenDecl.Base P).
  { constructor.
    - apply (venv_ord_const ord). apply (venv_ord_const (venv_add_const_vals_ordered b)).
      exact (@venv_add_const_vals_constants A [bVal] M a bVal (or_introl eq_refl)).
    - apply (venv_ord_const ord).
      exact (@venv_add_const_vals_constants M [cVal] N b cVal (or_introl eq_refl)). }
  eapply VDF_defeqDF; [|exact (@tprod P 0 VLZero h I)].
  apply VDF_sortDF; [cbn; tauto|exact I|intro;reflexivity].
Qed.

Theorem generated_step A E s :
  VEnvWF A -> DefEqInjectivity A ->
  venv_add_induct A (output s) = Some E ->
  VDeclWF A (VDInduct (output s)) E /\ DefEqInjectivity E.
Proof.
  intros wf inj add.
  pose proof (@VDeclWF_induct A E _ (independent_block (wf_generated s) add) add) as step.
  split; [exact step|]. destruct s.
  - exact (scheduled_declaration wf inj step (hidden_schedule wf add)).
  - exact (proj2 (proj2 (@extension A E false 1 (VLParam 0) wf (le_n 1) add)) inj).
  - exact (proj2 (proj2 (@extension A E true 0 VLZero wf I add)) inj).
Qed.

Print Assumptions read_proposal.
Print Assumptions read_generated.
Print Assumptions wf_generated.
Print Assumptions hidden_schedule.
Print Assumptions generated_step.
