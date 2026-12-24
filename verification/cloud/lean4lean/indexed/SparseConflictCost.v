(** The last positive alternative can be a consistent word or the
    conflict. Distinguishing it from the matching negative variant
    forces one more probe than counting the nonzero changes alone. *)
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
From Joint Require Import SparseConflictFamily.

Theorem late d n (t:machine n) : 0 < d -> forall s:list word,
  NoDup s -> s <> [] -> (forall w, In w s -> In w (pool d)) ->
  run t (baseline d) = false -> (forall w, In w s -> run t (positive d w) = true) ->
  exists w, In w s /\ length s <= paid d t (positive d w).
Proof.
  intro pos. induction t as [b|n xs f ih];intros s nd nonempty scope no yes.
  - destruct s as [|w s];[tauto|]. specialize (yes w (or_introl eq_refl)).
    cbn in no,yes. congruence.
  - cbn [run paid] in no,yes |- *.
    assert (dec : forall w, {val xs (positive d w) <> val xs (baseline d)} +
      {~val xs (positive d w) <> val xs (baseline d)}).
    { intros w. destruct (Nat.eq_dec (val xs (positive d w)) (val xs (baseline d)));tauto. }
    destruct (@Exists_dec _ (fun w => val xs (positive d w) <> val xs (baseline d)) s dec)
      as [found|none].
    + apply Exists_exists in found as [w [m diff]].
      destruct (@identify d w xs pos (scope w m) diff) as [key bill].
      destruct (in_split _ _ m) as (l & r & eq). subst s.
      destruct (NoDup_remove _ _ _ nd) as [distinct absent].
      assert (sub : incl (l ++ r) (l ++ w :: r)).
      { intros j a. apply in_app_or in a. apply in_or_app. cbn. tauto. }
      assert (share : forall j, In j (l ++ r) -> val xs (positive d j) = val xs (baseline d)).
      { intros j a. destruct (Nat.eq_dec (val xs (positive d j)) (val xs (baseline d))) as [e|ne];
          [exact e|].
        pose proof (proj1 (@identify d j xs pos (scope j (sub j a)) ne)) as other.
        rewrite key in other. subst j. contradiction. }
      destruct (list_eq_dec (list_eq_dec Bool.bool_dec) (l ++ r) []) as [done|more].
      * exists w. split;[assumption|]. apply (f_equal (@length word)) in done.
        rewrite !length_app in *. cbn [length] in *. lia.
      * assert (keep : forall j, In j (l ++ r) -> run (f (val xs (baseline d))) (positive d j) = true).
        { intros j a. rewrite <- (share j a). apply yes,sub,a. }
        destruct (ih _ _ distinct more (fun j a => scope j (sub j a)) no keep) as [j [a le]].
        exists j. split;[apply sub,a|]. rewrite (share j a).
        rewrite length_app. cbn [length]. rewrite bill. rewrite length_app in le. unfold word in *. lia.
    + assert (share : forall w, In w s -> val xs (positive d w) = val xs (baseline d)).
      { intros w m. destruct (Nat.eq_dec (val xs (positive d w)) (val xs (baseline d))) as [eq|ne];
          [assumption|]. exfalso. apply none,Exists_exists. now exists w. }
      assert (keep : forall j, In j s -> run (f (val xs (baseline d))) (positive d j) = true).
      { intros j a. rewrite <- (share j a). apply yes,a. }
      destruct (ih _ _ nd nonempty scope no keep) as [w [m le]].
      exists w. split;[assumption|]. rewrite (share w m). lia.
Qed.


Theorem lower d n (t:machine n) : 0 < d ->
  (forall v, vlevel_wf (arity d) v -> depth v = 1 ->
    (run t v = true <-> rank_two (world_at d v))) -> 2^d + 2 <= n.
Proof.
  intros pos ok.
  assert (no : run t (baseline d) = false).
  { apply not_true_is_false. rewrite (ok _ (proj1 (base d)) (proj1 (proj2 (base d)))).
    exact (proj1 (below d)). }
  assert (yes : forall w, In w (pool d) -> run t (positive d w) = true).
  { intros w m. destruct (@admissible d w pos m) as [(wf & dep & hit) _].
    exact (proj2 (ok _ wf dep) hit). }
  destruct (@population d pos) as [nd len].
  destruct (@late d n t pos (pool d) nd ltac:(discriminate) (fun w mem => mem) no yes)
    as (w & m & hi).
  unfold word in hi. rewrite len in hi. destruct (Nat.le_gt_cases (2^d+2) n);[assumption|].
  specialize (yes w m). rewrite (@need_zero d n t w m ltac:(lia)) in yes.
  destruct (@admissible d w pos m) as [_ (wf & dep & miss)].
  exact (False_rect _ (miss (proj1 (ok _ wf dep) yes))).
Qed.

Print Assumptions late.
Print Assumptions lower.
