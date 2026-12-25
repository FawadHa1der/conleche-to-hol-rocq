(** Two regimes cover more than the original two-constructor example.
    At positive rank the test is scope. Below an injective theory use
    ordinary synthesis. Neither test runs a reduction of the term. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal LabelledProgram BottomWorld
  Elimination ErasedRank Spectrum Pullback PrefixMatchBridge.
From Joint Require DLeafSimple DLeafDecide.
From Grove Require Import SelectorPull.
From Canopy Require Choice Fixed Under.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition regime F (high:bool):=VEnvWF F /\
  if high then at_number F 1 else Under.below F.

Lemma installed E F W v : vlevel_wf W v ->
  venv_add_induct venv_empty (Elim.decl W v)=Some E -> stable E F v ->
  regime F (negb (safe_target W v)).
Proof.
  intros w add hist. pose proof (Choice.first w add hist) as one.
  destruct hist as [_ [back [wf _]]]. split;[assumption|].
  destruct (safe_target W v) eqn:s.
  - exists E. exact (conj (VEnvDeclsWF_to_VEnvWF (Elim.step w add))
      (conj (proj1 (safe_target_exact w add) s) back)).
  - exact (proj1 one eq_refl).
Qed.

Lemma certified_low env tr F : certified env tr F -> regime F false.
Proof.
  intro c. pose proof (VEnvDeclsWF_to_VEnvWF (history c)) as wf.
  split;[assumption|]. exists F. exact (conj wf (conj (safe c) (@pull_id F))).
Qed.

Theorem selector F high : regime F high -> (high=true <-> at_number F 1).
Proof.
  destruct high;intros [wf ok];[split;auto|].
  split;[discriminate|]. intro one. destruct ok as (E&wfE&inj&back).
  exfalso. exact (@Choice.pull_forbidden E F 0 [] wfE inj back I (positive_witness wf one)).
Qed.

Fixpoint scoped n (t:tm tree) := match t with
  | var i=>i<?n
  | lam a t=>scoped (S n) t
  | app l r=>scoped n l && scoped n r
  end.

Lemma scope n t : scoped n t=true <-> Arrows.scoped n t.
Proof.
  induction t in n|-*;cbn [scoped Arrows.scoped].
  - apply Nat.ltb_lt.
  - apply IHt.
  - now rewrite andb_true_iff,IHt1,IHt2.
Qed.

Definition check (high:bool) G t T :=
  if high then scoped (length G) t
  else match DLeafDecide.synth bit G t with
       | Some X => if DLeafDecide.eq_formula X (DLeafSimple.classify bit T) then true else false
       | None => false end.
Definition some (high:bool) G t :=
  if high then scoped (length G) t
  else match DLeafDecide.synth bit G t with Some _=>true | None=>false end.
Definition equal (high:bool) G t u :=
  if high then scoped (length G) t && scoped (length G) u
  else DLeafDecide.compare bit G t u.

Section Judgments.
Context {F:VEnv} {high:bool} (h:regime F high) (U:nat).
Let wf:=proj1 h.

Lemma all G t T : high=true -> Arrows.scoped (length G) t ->
  VHasType F U (telescope G) (labelled B t) (A T).
Proof.
  intros pos st. pose proof (proj1 (selector h) pos) as one.
  refine ((proj2 (labelled_iff_universal wf)) _ U (telescope G) (length G) t B T _ _ _ _).
  - intros W K x P wk sx p. exact (render_prop wf one wk sx p).
  - apply valid,wf.
  - exact (@Fixed.slots F U G wf).
  - exact st.
  - intro i. apply strat_bottom_typed.
Qed.

Theorem checking G t T : check high G t T=true <->
  VHasType F U (telescope G) (labelled B t) (A T).
Proof.
  unfold check. case_eq high;intro branch;pose proof h as cert;rewrite branch in cert.
  - rewrite scope. split;[apply all;assumption|].
    intro a. exact (@Fixed.scope F U G t wf (ex_intro _ _ a)).
  - rewrite (@Under.accepted F wf (proj2 cert) U).
    destruct (DLeafDecide.synth bit G t);[destruct (DLeafDecide.eq_formula _ _)|];intuition congruence.
Qed.

Theorem inhabits G t : some high G t=true <-> VExprWF F U (telescope G) (labelled B t).
Proof.
  unfold some. case_eq high;intro branch;pose proof h as cert;rewrite branch in cert.
  - rewrite scope. split;[|apply Fixed.scope,wf].
    intro st. exists (A (leaf 0)). exact (@all G t (leaf 0) branch st).
  - rewrite (@Under.inhabits F wf (proj2 cert) U).
    destruct (DLeafDecide.synth bit G t);intuition congruence.
Qed.

Theorem equality G t u : equal high G t u=true <->
  VIsDefEqU F U (telescope G) (labelled B t) (labelled B u).
Proof.
  unfold equal. case_eq high;intro branch;pose proof h as cert;rewrite branch in cert.
  - rewrite andb_true_iff,!scope. split.
    + intros [a b]. exists (A (leaf 0)). exact (VDF_proofIrrel (formed wf U _ (leaf 0))
        (@all G t (leaf 0) branch a) (@all G u (leaf 0) branch b)).
    + intros [T eq]. split.
      * exact (@Fixed.scope F U G t wf (ex_intro _ _ (VIsDefEq_refl_l eq))).
      * exact (@Fixed.scope F U G u wf (ex_intro _ _ (VIsDefEq_refl_r eq))).
  - symmetry. exact (@Under.decision F wf (proj2 cert) U G t u).
Qed.
End Judgments.

Print Assumptions installed.
Print Assumptions certified_low.
Print Assumptions selector.
Print Assumptions scope.
Print Assumptions all.
Print Assumptions checking.
Print Assumptions inhabits.
Print Assumptions equality.
