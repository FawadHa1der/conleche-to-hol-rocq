(** If even the selector level is hidden, two additional rank
    queries suffice to determine its ceiling without a depth bound. *)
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
From Joint Require Import BlindRowLedger HiddenLower.

Definition classify W (f:oracle) :=
  let c := f [] in
  if f (repeat (S c) W) <=? c then Some c else None.

Lemma bounded W v : vlevel_wf W v ->
  val (repeat (S (val [] v)) W) v <= val [] v -> ceiling v = Some (val [] v).
Proof.
  intros wf small. apply ceiling_some. intro xs. rewrite strat_numeral_eval.
  pose proof (@mono W v [] xs wf ltac:(intros [|i] _;apply Nat.le_0_l)).
  set (c := val [] v) in *.
  assert (le : val (map (clip c) xs) v <= val (repeat (S c) W) v).
  { apply (@mono W v _ _ wf). intros i m. rewrite map_zero by reflexivity.
    rewrite (nth_indep _ _ (S c) ltac:(rewrite repeat_length;exact m)),nth_repeat.
    unfold clip. lia. }
  pose proof (clipped c xs v). unfold clip in *. lia.
Qed.

Theorem classify_exact W v : vlevel_wf W v -> classify W (eval v) = ceiling v.
Proof.
  intro wf. unfold classify,eval. symmetry.
  destruct (Nat.leb_spec (val (repeat (S (val [] v)) W) v) (val [] v)).
  - exact (bounded wf H).
  - destruct (ceiling v) as [k|] eqn:c;[|reflexivity].
    apply ceiling_some in c. pose proof (c []) as z. specialize (c (repeat (S (val [] v)) W)).
    rewrite strat_numeral_eval in c,z. lia.
Qed.

Theorem all_hidden J K rs W w : valid J K rs -> vlevel_wf W w ->
  ((regular K rs /\ equal_selectors (world J K rs) W w) <->
    decision (map (read J K) rs) (classify W (eval w)) = true).
Proof. intros ok wf. rewrite (classify_exact wf). exact (BlindRowLedger.exact ok wf). Qed.

(** At positive arity even deciding if the ceiling is infinite
    requires two queries in the absence of a depth bound. *)
Theorem lower W n (t:machine n) : 0 < W ->
  (forall v, vlevel_wf W v -> (run t v = true <-> ceiling v = None)) -> 2 <= n.
Proof.
  intros pos ok.
  assert (variable : run t (VLParam 0) = true).
  { apply (proj2 (ok (VLParam 0) pos)). apply ceiling_none. intro k. exists [k]. reflexivity. }
  assert (fixed : forall k, run t (strat_numeral k) <> true).
  { intros k yes. pose proof (proj1 (ok _ (vlevel_wf_mono _ (Nat.le_0_l W) (strat_numeral_wf k))) yes) as e.
    assert (c : ceiling (strat_numeral k) = Some k) by (apply ceiling_some;intro;reflexivity).
    congruence. }
  clear ok. destruct t as [b|n xs next].
  - specialize (fixed 0). contradiction.
  - destruct (Nat.eq_dec n 0) as [last|nonempty];[|lia].
    exfalso. apply (fixed (nth 0 xs 0)). cbn [run]. rewrite strat_numeral_eval.
    rewrite (@last_reply n _ (strat_numeral _) (VLParam 0) last). exact variable.
Qed.

Print Assumptions bounded.
Print Assumptions classify_exact.
Print Assumptions all_hidden.
Print Assumptions lower.
