(** When there are at least two markers and an outside coordinate,
    the two negative transcripts cannot both be tight. All separating
    examples have successor depth zero. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).

From Joint Require FlatLoud FlatQuiet.
Local Abbreviation loud := FlatLoud.loud.
Local Abbreviation quiet := FlatQuiet.quiet.

Lemma first_out h k x : 0<k -> 0<nth h x 0 -> active h k x=true.
Proof.
  intros nonempty on. apply (@choose h k x 0 ltac:(lia)).
  unfold live. rewrite (proj2 (Nat.eqb_neq 0 k) ltac:(lia)),Nat.add_0_r,Nat.ltb_lt.
  exact on.
Qed.

Lemma wasted h k x : 1<h -> 0<k ->
  val x (quiet h k)<>val x (loud h k) ->
  forall i,i<width h k -> FlatLoud.tag h k i x ->
    EscapePack.spare (width h k) (FlatQuiet.separates h k) x.
Proof.
  intros many out diff i il used. unfold quiet,loud,width in diff.
  rewrite paid in diff. cbn [peak vlevel_eval] in diff.
  destruct (active h k x) eqn:on;[lia|].
  assert (lit:0<nth (h+k) x 0) by lia.
  unfold FlatLoud.tag in used. destruct (Nat.ltb_spec i (h+k)).
  - pose proof (@FlatLoud.unique _ _ _ _ used (Nat.lt_succ_diag_r _) lit). lia.
  - apply FlatQuiet.quiet_spare;[assumption|right;split;[assumption|]].
    pose proof (proj2 used out) as off. destruct (Nat.eq_dec (val x (peak (h+k))) 0);
       [assumption|].
    pose proof (proj2 (proj2 (@WinnerPeak.bounds (h+k) h x)) ltac:(lia)).
    pose proof (@first_out h k x out ltac:(lia)). congruence.
Qed.

Lemma outside h k x : 1<h -> 0<k -> FlatLoud.alone (width h k) h x ->
  EscapePack.spare (width h k) (FlatQuiet.separates h k) x.
Proof.
  intros many out only. apply FlatQuiet.quiet_spare;[assumption|left].
  split;[now apply first_out,only|].
  destruct (Nat.eq_dec (nth (h+k) x 0) 0);[assumption|].
  pose proof (@FlatLoud.unique _ _ _ _ only (Nat.lt_succ_diag_r _) ltac:(lia)). lia.
Qed.

Theorem lower h k n (a:machine n) : 1<h -> 0<k -> solves h k a -> S (width h k)<=n.
Proof.
  intros many out ok. destruct (le_dec (S (width h k)) n);[assumption|exfalso].
  assert (excl:forall x,In x (transcript a (quiet h k)) ->
    EscapePack.spare (width h k) (FlatQuiet.separates h k) x -> False).
  { intros x mem spare. apply (@EscapePack.tight _ _ _ x (@FlatQuiet.apart h k many)
      (@FlatQuiet.cover h k n a ltac:(lia) ok) ltac:(rewrite HiddenCount.size;lia) mem).
    intros i il used. exfalso. now apply (spare i il). }
  destruct (EscapeLock.fork a (quiet h k) (loud h k)) as
    [same|(qs & x & left & right & mem & diff)].
  - destruct (@FlatLoud.axis_needed h k n a h ok ltac:(lia)) as [x [m only]].
    apply (excl x);[now rewrite same|now apply outside].
  - apply (@EscapePack.tight _ _ _ x (@FlatLoud.apart h k) (FlatLoud.cover ok)
      ltac:(rewrite HiddenCount.size;lia) (EscapeLock.inside right mem)).
    intros i il used. exfalso. apply (excl x (EscapeLock.inside left mem)).
    exact (@wasted h k x many out diff i il used).
Qed.

Print Assumptions first_out.
Print Assumptions wasted.
Print Assumptions outside.
Print Assumptions lower.
