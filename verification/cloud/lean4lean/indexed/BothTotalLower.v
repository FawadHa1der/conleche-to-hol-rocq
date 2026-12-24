(** A late positive instance forces input and output costs on
    the same transcript, in either order. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal.

Fixpoint spent n (t:strategy n) u v :=
  match t with
  | return_bool _ => 0
  | ask_input xs f => S (spent (f (val xs u)) u v)
  | ask_output xs f => spent (f (val xs v)) u v
  end.

Lemma input_only n (t:strategy n) u v :
  n <= spent t u v -> forall w, result t u v = result t u w.
Proof.
  induction t as [b|n xs next ih|n xs next ih];cbn [spent result];intros all w.
  - reflexivity.
  - apply ih. lia.
  - assert (bound : forall j (s:strategy j), spent s u v <= j).
    { intros j s. induction s as [r|j ys f hint|j ys f hint];cbn [spent];
      [lia|specialize (hint (val ys u));lia|specialize (hint (val ys v));lia]. }
    pose proof (bound _ (next (val xs v))). lia.
Qed.

Lemma mimic n (t:strategy n) u v :
  n <= S (spent t u v) -> exists c, result t u v = result t u (strat_numeral c).
Proof.
  induction t as [b|n xs next ih|n xs next ih];cbn [spent result];intro small.
  - exists 0. reflexivity.
  - apply ih. lia.
  - exists (val xs v). rewrite strat_numeral_eval. apply input_only. lia.
Qed.

Lemma constant k c : vlevel_wf (S k) (strat_numeral c) /\ peaks (S k) (strat_numeral c).
Proof.
  split.
  - exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _)).
  - intros xs. rewrite !strat_numeral_eval. lia.
Qed.

Lemma no_constant k u c : vlevel_wf (S k) u -> ~collapsed (env k u (strat_numeral c)).
Proof.
  intro w. destruct (constant k c) as [wf p].
  rewrite (@witness k _ _ w wf p).
  intros (i & _ & _ & l).
  pose proof (@dominates _ i l (ray i (S c))) as ge.
  rewrite ray_at,Nat.eqb_refl,strat_numeral_eval in ge. lia.
Qed.

Theorem extra k n (t:strategy n) u v :
  BothTotal.solves k t -> vlevel_wf (S k) u ->
  result t u v = true -> spent t u v + 2 <= n.
Proof.
  intros ok wu yes. destruct (Nat.lt_ge_cases (S (spent t u v)) n);[lia|].
  destruct (@mimic _ t u v H) as [c eq].
  destruct (constant k c) as [w p]. rewrite eq,(ok u _ wu w p) in yes.
  exact (False_rect _ (@no_constant k u c wu yes)).
Qed.

(** The alternative encountered last has already paid for all
    singleton probes. Output queries never split these alternatives. *)
Lemma late U n (t:strategy n) v : forall s,
  NoDup s -> s <> [] -> (forall i, In i s -> i < U) ->
  result t (full U) v = false ->
  (forall i, In i s -> result t (mask U i) v = true) ->
  exists i, In i s /\ length s <= spent t (mask U i) v.
Proof.
  induction t as [b|n xs next ih|n xs next ih];intros s nd nonempty scope base alt.
  - destruct s as [|i s];[tauto|]. specialize (alt i (or_introl eq_refl)).
    cbn in base,alt. congruence.
  - cbn [result spent] in base,alt |- *.
    destruct (@Exists_dec _ (fun i => single U i xs) s (fun i => single_dec U i xs))
      as [hit|miss].
    + apply Exists_exists in hit as [i [mem axis]]. pose proof (scope i mem) as bound.
      destruct (in_split _ _ mem) as (l & r & eq). subst s.
      destruct (NoDup_remove _ _ _ nd) as [distinct absent].
      assert (sub : incl (l ++ r) (l ++ i :: r)).
      { intros j m. apply in_app_or in m. apply in_or_app. cbn. tauto. }
      assert (share : forall j, In j (l ++ r) -> val xs (mask U j) = val xs (full U)).
      { intros j m. destruct (Nat.eq_dec (val xs (mask U j)) (val xs (full U))) as [same|diff];[assumption|].
        pose proof (unique bound axis (@difference U j xs (scope j (sub j m)) diff)) as e.
        subst j. contradiction. }
      destruct (list_eq_dec Nat.eq_dec (l ++ r) []) as [done|more].
      * exists i. split;[assumption|]. apply (f_equal (@length nat)) in done.
        rewrite !length_app in *. cbn [length] in *. lia.
      * assert (keep : forall j, In j (l ++ r) -> result (next (val xs (full U))) (mask U j) v = true).
        { intros j m. rewrite <- (share j m). apply alt,sub,m. }
        destruct (ih _ _ distinct more (fun j m => scope j (sub j m)) base keep) as [j [m le]].
        exists j. split;[apply sub,m|]. rewrite (share j m).
        rewrite !length_app in *. cbn [length] in *. lia.
    + assert (share : forall i, In i s -> val xs (mask U i) = val xs (full U)).
      { intros i m. destruct (Nat.eq_dec (val xs (mask U i)) (val xs (full U))) as [same|diff];[assumption|].
        exfalso. apply miss,Exists_exists. exists i. split;[assumption|].
        exact (@difference U i xs (scope i m) diff). }
      assert (keep : forall i, In i s -> result (next (val xs (full U))) (mask U i) v = true).
      { intros j m. rewrite <- (share j m). apply alt,m. }
      destruct (ih _ _ nd nonempty scope base keep) as [i [m le]].
      exists i. split;[assumption|]. rewrite (share i m). lia.
  - exact (ih (val xs v) s nd nonempty scope base alt).
Qed.

Theorem lower k n (t:strategy n) : BothTotal.solves k t -> S k+2 <= n.
Proof.
  intro ok. set (U := S k).
  destruct (scopes U 0) as (w & p & _).
  destruct (formed U) as [wf _].
  assert (base : result t (full U) (target U) = false).
  { apply not_true_is_false. rewrite (ok _ _ wf w p). unfold U at 2. rewrite (axis_test wf).
    intros (i & m & z).
    pose proof (@collect_lower (seq 0 U) (ray i 1) i ltac:(apply in_seq;unfold U;lia)) as ge.
    rewrite ray_at,Nat.eqb_refl in ge. unfold full in z. lia. }
  assert (scope : forall i, In i (seq 0 U) -> i < U) by (intros i m;apply in_seq in m;lia).
  assert (alt : forall i, In i (seq 0 U) -> result t (mask U i) (target U) = true).
  { intros i m. destruct (controlled (scope i m)) as [wi _].
    rewrite (ok _ _ wi w p). unfold U at 2. rewrite (axis_test wi). exists i. split;[apply scope,m|].
    assert (z : val (ray i 1) (omit U i) = 0).
    { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
    unfold mask. cbn [vlevel_eval]. now rewrite z. }
  destruct (@late U n t (target U) _ (seq_NoDup U 0) ltac:(discriminate) scope base alt)
    as (i & m & le).
  pose proof (@extra k n t _ _ ok (proj1 (controlled (scope i m))) (alt i m)).
  rewrite length_seq in le. unfold U in *. lia.
Qed.

Print Assumptions input_only.
Print Assumptions mimic.
Print Assumptions constant.
Print Assumptions no_constant.
Print Assumptions extra.
Print Assumptions late.
Print Assumptions lower.
