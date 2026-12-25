From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratClosed Elimination ErasedRank GenericRank Spectrum
  Unbounded CollapseTest Pullback PullTrace TwoBound SparseGraph SparseUniverse
  SparseEval SparseSound SparseCast SparseHistory SparseSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import PrefixMatchReplay HighObserver.
From Grove Require Import SelectorPull.

Inductive extends (E:VEnv) : list VDecl -> VEnv -> Prop :=
| start : extends E [] E
| more d A F ds : extends E ds A -> VDeclWF A d F ->
    EquationsOK A d -> extends E (d::ds) F.

Lemma route E ds F : VEnvWF E -> extends E ds F ->
  VEnvWF F /\ venv_ordered E F /\ Pull F E.
Proof.
  intros wf h. induction h as [|d A F ds _ [wa [ext back]] step eq].
  - split;[exact wf|]. split;[apply venv_ordered_refl|apply pull_id].
  - destruct (VDeclWF_wf wa step) as [wf' plus].
    split;[exact wf'|]. split;[exact (venv_ordered_trans ext plus)|].
    exact (pull_compose (pull_decl wa step eq) back).
Qed.

Theorem suffix E F W v ds :
  vlevel_wf W v -> venv_add_induct venv_empty (Elim.decl W v)=Some E ->
  extends E ds F -> stable E F v.
Proof.
  intros w add steps.
  destruct (route (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) steps) as [wf [ext back]].
  exact (transport w add wf ext back).
Qed.

Lemma split_history ds tail F : VEnvDeclsWF (ds++tail) F ->
  forallb no_fresh_equations ds=true ->
  exists E,VEnvDeclsWF tail E /\ extends E ds F.
Proof.
  induction ds as [|d ds ih] in F|-*;intros h good.
  - exists F. split;[exact h|constructor].
  - apply andb_true_iff in good as [one rest]. cbn in h.
    inversion h as [|A F' head tail' step old];subst.
    destruct (ih A old rest) as [E [base steps]].
    exists E. split;[exact base|exact (more steps step (@no_fresh_ok A d one))].
Qed.

Theorem checked W v ds F : vlevel_wf W v ->
  VEnvDeclsWF (ds++[VDInduct (Elim.decl W v)]) F ->
  forallb no_fresh_equations ds=true ->
  exists E,venv_add_induct venv_empty (Elim.decl W v)=Some E /\ stable E F v.
Proof.
  intros w hist good.
  destruct (@split_history ds _ _ hist good) as [A [old steps]].
  destruct (exists_addInduct (Elim.declaration_wf w)) as [E add].
  pose proof (PrefixMatchReplay.unique old (Elim.step w add)). subst A.
  exists E. split;[exact add|exact (suffix w add steps)].
Qed.

Print Assumptions route.
Print Assumptions suffix.
Print Assumptions split_history.
Print Assumptions checked.
