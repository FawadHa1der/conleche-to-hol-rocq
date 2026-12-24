(** One recursor. Every numerical cut is crossed independently of the
    formula. Only escape can distinguish a satisfying assignment.
    The extra variable t is independent of the CNF signal and slots. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Numerical Unbounded Escape LabelledProgram
  LimitDecl MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum
  SharedContext SharedProgram SharedCNF SharedSAT.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition extra d := VLParam (arity d).
Definition low d := VLMax (extra d) (input d).
Definition high d f := VLMax (VLSucc (extra d)) (gates f).
Definition rank d : ranks := fun _ => low d.
Definition width_of d : width := fun _ => arity d.
Definition rules d f : list entry := [(nameF,high d f)].
Definition model d f := world (rank d) (width_of d) (rules d f).

Lemma valid_model d f : scoped d f -> valid (rank d) (width_of d) (rules d f).
Proof.
  intro sc. split; [exact (proj1 (SharedSAT.installed sc))|].
  intros n v [e|[]]. injection e as <- <-.
  assert (p : vlevel_wf (S (arity d)) (extra d)) by exact (le_n _).
  split.
  - exact (conj p (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (input_wf d))).
  - exact (conj p (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (proj2 (output_wf sc)))).
Qed.

Lemma budget d f : depth (low d) = 0 /\ depth (high d f) = 1 /\
  nodes (low d) + nodes (high d f) = 7 + 10*d + 2*(length f + length (concat f)).
Proof.
  unfold low,high,extra. cbn [nodes depth].
  rewrite gates_cost,gates_depth. destruct (input_cost d). lia.
Qed.

Lemma relay d f b : crosses (rank d) (rules d f) b.
Proof.
  set (xs := repeat 0 (arity d) ++ [b]).
  assert (h : forall i, i < arity d -> nth i xs 0 = nth i [] 0).
  { intros i le. unfold xs. rewrite app_nth1 by (rewrite repeat_length;lia).
    rewrite nth_repeat. now destruct i. }
  assert (z : vlevel_eval xs (input d) = 0).
  { rewrite (same_eval h (input_wf d)).
    clear h xs. induction d; [reflexivity|]. cbn [input vlevel_eval]. now rewrite IHd. }
  assert (t : vlevel_eval xs (extra d) = b).
  { change (nth (arity d) xs 0 = b). unfold xs.
    rewrite app_nth2 by (rewrite repeat_length;lia). now rewrite repeat_length,Nat.sub_diag. }
  exists nameF,(high d f),xs. split; [now left|].
  unfold leap,rank,low,high. cbn [vlevel_eval]. rewrite z,t. lia.
Qed.

Lemma quiet d p t : vlevel_eval (encode d p t) (extra d) = 0.
Proof.
  change (nth (arity d) (encode d p t) 0 = 0).
  apply nth_overflow. unfold arity,encode. cbn [length]. revert p.
  induction d as [|d ih];intro p;[reflexivity|].
  cbn [values length]. specialize (ih (fun i => p (S i))). lia.
Qed.

Theorem escape_exact d f : scoped d f ->
  (escapes (rank d) (rules d f) <-> satisfiable f).
Proof.
  intro sc. split.
  - intros [n [v [xs [[e|[]] gap_witness]]]]. injection e as <- <-.
    unfold gap in gap_witness. rewrite (proj1 (proj2 (budget d f))) in gap_witness.
    unfold rank,low,high in gap_witness. cbn [vlevel_eval] in gap_witness.
    exists (decode xs). apply (extract sc). lia.
  - intros [p sat]. exists nameF,(high d f),(encode d p 3). split;[now left|].
    unfold gap. rewrite (proj1 (proj2 (budget d f))). unfold rank,low,high.
    cbn [vlevel_eval]. rewrite quiet.
    pose proof (signal 3 sc sat). pose proof (@cheap d p 3 d (le_n _)). lia.
Qed.

Section Semantic.
Context {d:nat} {f:formula} (sc:scoped d f).
Let ok := valid_model sc.

Theorem history :
  VEnvDeclsWF [VDInduct (block (rank d) (width_of d) (rules d f))] (model d f) /\
  labelled_programs (model d f) /\ ~ DefEqInjectivity (model d f).
Proof.
  exact (conj (trace ok) (conj (proj2 (proj1 (program_exact ok)) (relay d f 0))
    (proj1 (preservation ok (relay d f 0))))).
Qed.

Theorem all_numbers : numerical (model d f).
Proof. unfold model. rewrite (numerical_iff ok), (all_spec ok). apply relay. Qed.

Theorem symbolic : collapsed (model d f) <-> satisfiable f.
Proof.
  unfold model. rewrite (total ok), (escape_exact sc).
  split;[tauto|intro h;exact (conj (relay d f) h)].
Qed.

Theorem contextual_test g : scoped d g ->
  (contextual (rank d) (width_of d) (rules d f) (rules d g) <->
    (satisfiable f <-> satisfiable g)).
Proof.
  intro sg. rewrite (context_exact ok (valid_model sg)).
  unfold profile. rewrite (escape_exact sc),(escape_exact sg).
  split;[tauto|intro h;split;[intro b;split;intro;apply relay|exact h]].
Qed.
End Semantic.

Print Assumptions valid_model.
Print Assumptions budget.
Print Assumptions relay.
Print Assumptions quiet.
Print Assumptions escape_exact.
Print Assumptions history.
Print Assumptions all_numbers.
Print Assumptions symbolic.
Print Assumptions contextual_test.
