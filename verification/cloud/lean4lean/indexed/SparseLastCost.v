(** In any adaptive solver a single positive transcript needs all
    exponentially many paid questions and one zero-input question. *)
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
From Joint Require Import SparseLast.

Definition toll d xs := if 0 <? val xs (input d) then 1 else 0.
Fixpoint paid d n (t:machine n) v :=
  match t with
  | stop _ => 0
  | query xs f => toll d xs + paid d (f (val xs v)) v
  end.

Lemma limit d n (t:machine n) v : paid d t v <= n.
Proof.
  induction t as [b|n xs f ih];[reflexivity|].
  cbn [paid]. specialize (ih (val xs v)). unfold toll. destruct (_ <? _);lia.
Qed.

Lemma full n (t:machine n) w :
  n <= paid (length w) t (changed w) -> run t (changed w) = run t (closed w).
Proof.
  induction t as [b|n xs f ih];[reflexivity|].
  cbn [paid run]. pose proof (limit (length w) (f (val xs (changed w))) (changed w)).
  unfold toll. destruct (Nat.ltb_spec 0 (val xs (input (length w)))) as [pos|neg];[|lia].
  rewrite <- (@coincide w xs pos). intro le. apply ih. lia.
Qed.

Lemma charged d w xs : 0 < d -> length w = d ->
  val xs (changed w) <> val xs (baseline d) ->
  read_word d xs = w /\ toll d xs = 1.
Proof.
  intros pos <- diff. split;[exact (@reveal w xs diff)|].
  unfold toll. rewrite (proj2 (Nat.ltb_lt _ _) (@SparseLast.positive w xs pos diff)). reflexivity.
Qed.

Theorem late d n (t:machine n) : 0 < d -> forall s:list word,
  NoDup s -> s <> [] -> (forall w, In w s -> length w = d) ->
  run t (baseline d) = false -> (forall w, In w s -> run t (changed w) = true) ->
  exists w, In w s /\ length s <= paid d t (changed w).
Proof.
  intro pos. induction t as [b|n xs f ih];intros s nd nonempty scope no yes.
  - destruct s as [|w s];[tauto|]. specialize (yes w (or_introl eq_refl)).
    cbn in no,yes. congruence.
  - cbn [run paid] in no,yes |- *.
    assert (dec : forall w, {val xs (changed w) <> val xs (baseline d)} +
      {~val xs (changed w) <> val xs (baseline d)}).
    { intros w. destruct (Nat.eq_dec (val xs (changed w)) (val xs (baseline d)));tauto. }
    destruct (@Exists_dec _ (fun w => val xs (changed w) <> val xs (baseline d)) s dec)
      as [found|none].
    + apply Exists_exists in found as [w [m diff]].
      destruct (@charged d w xs pos (scope w m) diff) as [key bill].
      destruct (in_split _ _ m) as (l & r & eq). subst s.
      destruct (NoDup_remove _ _ _ nd) as [distinct absent].
      assert (sub : incl (l ++ r) (l ++ w :: r)).
      { intros j a. apply in_app_or in a. apply in_or_app. cbn. tauto. }
      assert (share : forall j, In j (l ++ r) -> val xs (changed j) = val xs (baseline d)).
      { intros j a. destruct (Nat.eq_dec (val xs (changed j)) (val xs (baseline d))) as [e|ne];
          [exact e|].
        pose proof (proj1 (@charged d j xs pos (scope j (sub j a)) ne)) as other.
        rewrite key in other. subst j. contradiction. }
      destruct (list_eq_dec (list_eq_dec Bool.bool_dec) (l ++ r) []) as [done|more].
      * exists w. split;[assumption|]. apply (f_equal (@length word)) in done.
        rewrite !length_app in *. cbn [length] in *. lia.
      * assert (keep : forall j, In j (l ++ r) -> run (f (val xs (baseline d))) (changed j) = true).
        { intros j a. rewrite <- (share j a). apply yes,sub,a. }
        destruct (ih _ _ distinct more (fun j a => scope j (sub j a)) no keep) as [j [a le]].
        exists j. split;[apply sub,a|]. rewrite (share j a).
        rewrite length_app. cbn [length]. rewrite bill. rewrite length_app in le. unfold word in *. lia.
    + assert (share : forall w, In w s -> val xs (changed w) = val xs (baseline d)).
      { intros w m. destruct (Nat.eq_dec (val xs (changed w)) (val xs (baseline d))) as [eq|ne];
          [assumption|]. exfalso. apply none,Exists_exists. now exists w. }
      assert (keep : forall j, In j s -> run (f (val xs (baseline d))) (changed j) = true).
      { intros j a. rewrite <- (share j a). apply yes,a. }
      destruct (ih _ _ nd nonempty scope no keep) as [w [m le]].
      exists w. split;[assumption|]. rewrite (share w m). lia.
Qed.

Theorem lower d P n (t:machine n) : 0 < d -> (P = rank_two \/ P = collapsed) ->
  (forall v, vlevel_wf (arity d) v -> depth v = 1 ->
    (run t v = true <-> P (world_at d v))) -> 2^d + 1 <= n.
Proof.
  intros pos test ok.
  assert (no : run t (baseline d) = false).
  { apply not_true_is_false. rewrite (ok _ (proj1 (base d)) (proj1 (proj2 (base d)))).
    destruct test as [-> | ->];[exact (proj1 (below d))|exact (proj2 (below d))]. }
  assert (scope : forall w, In w (words d) -> length w = d) by (intros w m;now apply lengths).
  assert (yes : forall w, In w (words d) -> run t (changed w) = true).
  { intros w m. apply scope in m. subst d. destruct (alternative w) as [wf dep].
    rewrite (ok _ wf dep). destruct test as [-> | ->];[exact (proj1 (above w))|exact (proj2 (above w))]. }
  assert (nonempty : words d <> []).
  { intro empty. pose proof (count d). rewrite empty in H. cbn in H.
    pose proof (Nat.pow_nonzero 2 d ltac:(lia)). lia. }
  destruct (@late d n t pos (words d) (distinct d) nonempty scope no yes) as [w [m hi]].
  rewrite count in hi. destruct (Nat.le_gt_cases (2^d+1) n);[assumption|].
  specialize (yes w m). specialize (scope w m). subst d.
  rewrite (@full n t w ltac:(lia)) in yes.
  destruct (SparseLast.scope w) as [wf dep]. rewrite (ok _ wf dep) in yes.
  destruct (@misses w pos) as [r c]. destruct test as [-> | ->];exfalso;auto.
Qed.

Print Assumptions limit.
Print Assumptions full.
Print Assumptions charged.
Print Assumptions late.
Print Assumptions lower.
