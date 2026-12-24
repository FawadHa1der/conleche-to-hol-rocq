(** Empty word marks the inconsistent alternative. Since d>0, it
    is distinct from every complete assignment. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF SparseGate SparseQueries.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseLast SparseLastCost SparseConflict.

Definition pool d := [] :: words d.
Definition positive d (w:word) := match w with [] => lifted d | _ => changed w end.
Definition negative d (w:word) := match w with [] => shut d | _ => closed w end.
Definition key d xs := if val xs (input d) <? val xs a then read_word d xs else [].

Lemma population d : 0 < d -> NoDup (pool d) /\ length (pool d) = S (2^d).
Proof.
  intro h. unfold pool. split.
  - constructor;[rewrite lengths;cbn;lia|apply distinct].
  - cbn [length]. now rewrite count.
Qed.

Lemma admissible d w : 0 < d -> In w (pool d) ->
  (vlevel_wf (arity d) (positive d w) /\ depth (positive d w) = 1 /\
    rank_two (world_at d (positive d w))) /\
  (vlevel_wf (arity d) (negative d w) /\ depth (negative d w) = 1 /\
    ~rank_two (world_at d (negative d w))).
Proof.
  intros h m. destruct w as [|b w].
  - destruct (@scopes d h) as (wv & dep & wv' & dep'). cbn [positive negative].
    exact (conj (conj wv (conj dep (@SparseConflict.up d h)))
      (conj wv' (conj dep' (@down d h)))).
  - destruct m as [bad|m];[discriminate|]. apply lengths in m. subst d.
    destruct (alternative (b::w)) as [p a], (scope (b::w)) as [q c].
    exact (conj (conj p (conj a (proj1 (above _))))
      (conj q (conj c (proj1 (@misses _ h))))).
Qed.

Lemma identify d w xs : 0 < d -> In w (pool d) ->
  val xs (positive d w) <> val xs (baseline d) ->
  key d xs = w /\ toll d xs = 1.
Proof.
  intros h m diff. unfold key. destruct w as [|b w].
  - destruct (@conflict d xs h diff) as [p low].
    rewrite (proj2 (Nat.ltb_ge _ _) low). unfold toll. rewrite (proj2 (Nat.ltb_lt _ _) p).
    now split.
  - destruct m as [bad|m];[discriminate|]. apply lengths in m. subst d.
    pose proof (@changed_only (b::w) xs diff) as gt.
    rewrite (proj2 (Nat.ltb_lt _ _) gt).
    exact (@charged _ (b::w) xs h eq_refl diff).
Qed.

Lemma agree d w xs : In w (pool d) -> 0 < val xs (input d) ->
  val xs (positive d w) = val xs (negative d w).
Proof.
  intro m. destruct w as [|b w];[exact (@same d xs)|].
  destruct m as [bad|m];[discriminate|]. apply lengths in m. subst d.
  exact (@coincide (b::w) xs).
Qed.

Lemma need_zero d n (t:machine n) w : In w (pool d) ->
  n <= paid d t (positive d w) -> run t (positive d w) = run t (negative d w).
Proof.
  intro m. induction t as [b|n xs f ih];[reflexivity|].
  cbn [paid run]. pose proof (limit d (f (val xs (positive d w))) (positive d w)).
  unfold toll. destruct (Nat.ltb_spec 0 (val xs (input d))) as [pos|neg];[|lia].
  rewrite <- (@agree d w xs m pos). intro le. apply ih. lia.
Qed.

Print Assumptions population.
Print Assumptions admissible.
Print Assumptions identify.
Print Assumptions agree.
Print Assumptions need_zero.
