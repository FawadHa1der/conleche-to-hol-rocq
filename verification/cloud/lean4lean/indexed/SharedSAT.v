(** In this single-recursor family the first positive rank always
    passes. A second numerical rank is already equivalent to solving
    the encoded formula, and to full symbolic collapse. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Numerical Unbounded Escape LabelledProgram
  LimitDecl MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum
  SharedContext SharedProgram SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition J d : ranks := fun _ => input d.
Definition K d : width := fun _ => d+d.
Definition rows f : list entry := [(nameF,output f)].
Definition theory d f := world (J d) (K d) (rows f).

Lemma installed d f : scoped d f -> valid (J d) (K d) (rows f).
Proof.
  intro h. split.
  - cbn [rows map fst]. repeat first [apply NoDup_cons | apply NoDup_nil |
      solve [cbn; intuition discriminate]].
  - intros n v [e|[]]. injection e as <- <-. exact (conj (input_wf d) (output_wf h)).
Qed.

Lemma initial d f : crosses (J d) (rows f) 0.
Proof.
  assert (zero : vlevel_eval [] (input d) = 0).
  { induction d; [reflexivity|]. cbn [input vlevel_eval]. rewrite IHd. reflexivity. }
  exists nameF,(output f),[]. split; [now left|].
  unfold leap,J,output. cbn [vlevel_eval]. lia.
Qed.

Lemma witness_high d f : scoped d f -> crosses (J d) (rows f) 1 -> satisfiable f.
Proof.
  intros sc [n [v [xs [[e|[]] h]]]]. injection e as <- <-.
  unfold leap,J,output in h. cbn [vlevel_eval] in h.
  exists (decode xs). apply (extract sc). lia.
Qed.

Lemma all_cuts d f : scoped d f -> satisfiable f -> forall b, crosses (J d) (rows f) b.
Proof.
  intros sc [p sat] [|b]; [apply initial|].
  exists nameF,(output f),(encode d p (S (S b))). split; [now left|].
  pose proof (signal (S (S b)) sc sat).
  pose proof (@cheap d p (S (S b)) d (le_n _)).
  unfold leap,J,output. cbn [vlevel_eval]. lia.
Qed.

Lemma free_signal d f : scoped d f -> satisfiable f -> escapes (J d) (rows f).
Proof.
  intros sc [p sat]. exists nameF,(output f),(encode d p 3). split; [now left|].
  pose proof (signal 3 sc sat). pose proof (@cheap d p 3 d (le_n _)).
  unfold gap,J. rewrite output_depth. unfold output. cbn [vlevel_eval]. lia.
Qed.

Section Reduction.
Context {d:nat} {f:formula} (sc:scoped d f).
Let ok := installed sc.

Theorem history :
  VEnvDeclsWF [VDInduct (block (J d) (K d) (rows f))] (theory d f) /\
  at_number (theory d f) 1 /\ labelled_programs (theory d f) /\
  ~ DefEqInjectivity (theory d f).
Proof.
  exact (conj (trace ok) (conj (proj2 (start_exact ok) (initial d f))
    (conj (proj2 (proj1 (program_exact ok)) (initial d f))
      (proj1 (preservation ok (initial d f)))))).
Qed.

Theorem rank_two : at_number (theory d f) 2 <-> satisfiable f.
Proof.
  unfold theory. rewrite (rank_exact ok). split.
  - intro h. exact (witness_high sc (h 1 (le_n _))).
  - intros h b _. exact (all_cuts sc h b).
Qed.

Theorem total_exact : collapsed (theory d f) <-> satisfiable f.
Proof.
  unfold theory. rewrite (total ok). split.
  - intros [c _]. exact (witness_high sc (c 1)).
  - intro h. exact (conj (all_cuts sc h) (free_signal sc h)).
Qed.

Theorem numerical_exact : numerical (theory d f) <-> satisfiable f.
Proof.
  unfold theory. rewrite (numerical_iff ok), (all_spec ok).
  split; [intro c; exact (witness_high sc (c 1))|apply (all_cuts sc)].
Qed.

Theorem head_exact : HeadPreserves (theory d f) <-> satisfiable f.
Proof.
  rewrite <- total_exact. unfold theory.
  exact (iff_trans (proj1 (proj2 (preservation ok (initial d f)))) (iff_sym (collapse_exact ok))).
Qed.

Theorem decision : totalb (J d) (K d) (rows f) = true <-> satisfiable f.
Proof. rewrite <- (collapse_exact ok). exact total_exact. Qed.
End Reduction.

Definition clash : formula := [[(0,true)];[(0,false)]].
Definition choice : formula := [[(0,true);(1,false)];[(0,false)]].

Example controls :
  totalb (J 0) (K 0) (rows []) = true /\
  totalb (J 0) (K 0) (rows [[]]) = false /\
  totalb (J 1) (K 1) (rows clash) = false /\
  totalb (J 2) (K 2) (rows choice) = true.
Proof. vm_compute. repeat split. Qed.

(** Exact counts for level constructors, treating a variable index as
    the label of one node. The input formula uses d variable slots. *)
Fixpoint nodes v :=
  match v with
  | VLParam _ | VLZero => 1
  | VLSucc a => S (nodes a)
  | VLMax a b | VLIMax a b => S (nodes a + nodes b)
  end.

Lemma input_cost d : nodes (input d) = 1 + 10*d /\ depth (input d) = 0.
Proof.
  induction d as [|d [ih h]]; [now split|].
  change (S (nodes (input d) + 9) = 1 + 10 * S d /\ Nat.max (depth (input d)) 0 = 0).
  lia.
Qed.

Lemma disj_cost c : nodes (disj c) = 1 + 2 * length c.
Proof.
  induction c as [|[i b] c ih]; [reflexivity|].
  destruct b; cbn [nodes length disj wire pos neg fst snd]; lia.
Qed.

Lemma gates_cost f :
  nodes (gates f) = 1 + 2 * (length f + length (concat f)).
Proof.
  induction f as [|c f ih]; [reflexivity|].
  cbn [gates nodes concat length]. rewrite disj_cost,length_app. lia.
Qed.

Theorem size d f :
  nodes (input d) + nodes (output f) =
  5 + 10*d + 2 * (length f + length (concat f)).
Proof.
  unfold output. cbn [nodes]. rewrite gates_cost,(proj1 (input_cost d)). lia.
Qed.

Print Assumptions installed.
Print Assumptions initial.
Print Assumptions witness_high.
Print Assumptions all_cuts.
Print Assumptions free_signal.
Print Assumptions history.
Print Assumptions rank_two.
Print Assumptions total_exact.
Print Assumptions numerical_exact.
Print Assumptions head_exact.
Print Assumptions decision.
Print Assumptions controls.
Print Assumptions input_cost.
Print Assumptions disj_cost.
Print Assumptions gates_cost.
Print Assumptions size.
