(** In a valid shared block without any origin crossing, rank one
    and total collapse coincide, and one original row suffices. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds SharedSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import OriginAxis.

Definition safe_origin (J:ranks) (rs:list entry) :=
  forall n v, In (n,v) rs -> ~ leap (J n) v 0 [].
Definition test (J:ranks) (K:width) (rs:list entry) :=
  existsb (fun p => fires (S (K (fst p))) (J (fst p)) (snd p)) rs.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.

Theorem cut : test J K rs = true <-> crosses J rs 0.
Proof.
  unfold test. rewrite existsb_exists. split.
  - intros [[n v] [m y]]. destruct (proj2 ok n v m) as [_ wf].
    destruct (proj1 (decides (J n) wf) y) as [xs h]. now exists n,v,xs.
  - intros (n & v & xs & m & h). exists (n,v). split;[assumption|].
    apply (proj2 (decides (J n) (proj2 (proj2 ok n v m)))). now exists xs.
Qed.

Theorem one : at_number E 1 <-> test J K rs = true.
Proof.
  unfold E. rewrite cut, (rank_exact ok). split;[intro h;apply h;lia|].
  intros h b lt. now replace b with 0 by lia.
Qed.

Lemma jump n v : In (n,v) rs -> signal (S (K n)) (J n) v -> collapsed E.
Proof.
  intros m [i [lt all]]. apply (activation ok).
  - apply (proj2 (numerical_iff ok)),(proj2 (all_spec ok)).
    intro b. exists n,v,(ray i (S b)). split;[assumption|].
    specialize (all (S b)). unfold leap. lia.
  - exists n,v,(ray i (S (depth v))). split;[assumption|].
    specialize (all (S (depth v))). unfold gap. lia.
Qed.

Lemma starts : collapsed E -> test J K rs = true.
Proof.
  intro all. apply cut. apply (proj1 (collapse_exact ok)) in all.
  unfold totalb in all. rewrite andb_true_iff in all. exact (proj1 (all_spec ok) (proj1 all) 0).
Qed.

Hypothesis safe : safe_origin J rs.

Lemma select : test J K rs = true ->
  exists n v, In (n,v) rs /\ signal (S (K n)) (J n) v.
Proof.
  rewrite cut. intros (n & v & xs & m & h).
  destruct (@dichotomy (S (K n)) (J n) v xs (proj2 (proj2 ok n v m)) h) as [bad|out].
  - exact (False_rect _ (safe m bad)).
  - now exists n,v.
Qed.

Theorem total : collapsed E <-> test J K rs = true.
Proof. split;[apply starts|]. intros h. destruct (select h) as (n & v & m & s). exact (jump m s). Qed.

Theorem binary : at_number E 1 <-> collapsed E.
Proof. now rewrite one,total. Qed.
End Block.

Lemma restrict {A} (heads rest:list A) x : NoDup (heads ++ rest) ->
  In x rest -> NoDup (heads ++ [x]).
Proof.
  intros nod mem. induction heads as [|y heads ih].
  - constructor;[intro h;exact h|constructor].
  - inversion nod as [|? ? fresh sub];subst. constructor;[|auto].
    intro m. apply fresh. apply in_app_iff in m. apply in_app_iff.
    destruct m as [h|[<-|[]]];auto.
Qed.

Theorem single J K rs :
  valid J K rs -> safe_origin J rs -> at_number (world J K rs) 1 ->
  exists n v, In (n,v) rs /\ valid J K [(n,v)] /\ collapsed (world J K [(n,v)]).
Proof.
  intros ok safe rank.
  destruct (select ok safe (proj1 (one ok) rank)) as (n & v & mem & s).
  assert (small : valid J K [(n,v)]).
  { split.
    - refine (@restrict name [nameB;nameL;nameR] (map (@fst name VLevel) rs) n (proj1 ok) _).
      exact (in_map (@fst name VLevel) rs (n,v) mem).
    - intros i w [e|[]]. injection e as <- <-. exact (proj2 ok _ _ mem). }
  exists n,v. split;[assumption|]. split;[assumption|].
  exact (@jump J K [(n,v)] small n v (or_introl eq_refl) s).
Qed.

Theorem boundary J K n : J n = VLZero -> valid J K [(n,VLSucc VLZero)] ->
  at_number (world J K [(n,VLSucc VLZero)]) 1 /\
  ~ at_number (world J K [(n,VLSucc VLZero)]) 2 /\
  ~ collapsed (world J K [(n,VLSucc VLZero)]).
Proof.
  intros zero ok.
  assert (miss : ~ crosses J [(n,VLSucc VLZero)] 1).
  { intros (m & v & xs & [eq|[]] & lo & hi). injection eq as <- <-. exact (Nat.lt_irrefl 1 hi). }
  split.
  - apply (proj2 (one ok)),(proj2 (cut ok)).
    exists n,(VLSucc VLZero),[]. split;[now left|]. unfold leap. rewrite zero. cbn;lia.
  - split.
    + intro h. exact (miss (proj1 (rank_exact ok 2) h 1 (le_n 2))).
    + intro h. apply (proj1 (collapse_exact ok)) in h.
      unfold totalb in h. apply andb_true_iff in h. exact (miss (proj1 (all_spec ok) (proj1 h) 1)).
Qed.

Print Assumptions cut.
Print Assumptions one.
Print Assumptions jump.
Print Assumptions starts.
Print Assumptions select.
Print Assumptions total.
Print Assumptions binary.
Print Assumptions restrict.
Print Assumptions single.
Print Assumptions boundary.

Theorem spectrum J K rs W u : valid J K rs -> safe_origin J rs -> vlevel_wf W u ->
  (equal_selectors (world J K rs) W u <-> ceiling u = Some 0 \/ test J K rs = true).
Proof.
  intros ok safe wu. pose proof (VEnvDeclsWF_to_VEnvWF (trace ok)) as wf.
  rewrite (selector_spectrum wf wu). destruct (ceiling u) as [[|k]|].
  - split;[auto|intro;apply at_zero,wf].
  - rewrite (rank_exact ok). split.
    + intro h. right. apply (proj2 (cut ok)). apply h. lia.
    + intros [bad|fire];[discriminate|].
      pose proof (proj2 (total ok safe) fire) as h.
      apply (proj1 (collapse_exact ok)) in h. unfold totalb in h.
      apply andb_true_iff in h. intros b _. exact (proj1 (all_spec ok) (proj1 h) b).
  - rewrite (total ok safe). split;[auto|intros [bad|hit];[discriminate|assumption]].
Qed.

Example counterexample :
  let E := world (fun _ => VLZero) (fun _ => 0) [(nameF,VLSucc VLZero)] in
  at_number E 1 /\ ~ at_number E 2 /\ ~ collapsed E.
Proof.
  apply boundary;[reflexivity|]. split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros i v [eq|[]]. injection eq as <- <-. split;exact I.
Qed.

Print Assumptions spectrum.
Print Assumptions counterexample.
