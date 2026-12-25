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
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

From Joint Require FilterBudget PeakBatch DeepRoster.
From Joint Require MenuMasks TripleRow TwinProbe PeakCount FilterCount WindowExactCount.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (bcut h k)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation low := GuardCover.readout.
Local Abbreviation high := PeakBatch.ask.
From Joint Require Import AtlasRows.
From Joint Require CensusEscape.
From Joint Require TripleAsk TriplePack DepthGather DepthRows DepthRay PeakStep AtlasPay.
Local Abbreviation short := FilterBudget.short.
Local Abbreviation amt := MarkerSplit.charge.
From Joint Require PairTwoRows.
Local Abbreviation rows := PairTwoRows.rows.

(** On surviving tickets the high winner and its binary support
    recover the low price. Inner tickets use the low winner in both tests
    whenever the marker point is cheap. *)
Definition affordable h k (g:FilterReuse.oracle) (t:MarkerCount.tag) :=
  if fst t then (g (binary (fst (snd t)))<=?bcut h k) && (g (high h k t)<=?ccut h k)
  else g (low h k t)<=?bcut h k.

Definition feasible h k (g:FilterReuse.oracle) (t:MarkerCount.tag) :=
  if fst t then g (high h k t)<=?ccut h k else g (low h k t)<=?bcut h k.

Lemma below h k j u g t : DeepRoster.knows u (rows h k j) g ->
  In t (short h k j) ->
  (affordable h k g t=true <-> val (low h k t) u<=bcut h k).
Proof.
  intros same mem. pose proof (same _ (@PairTwoRows.recorded h k j t mem)) as get.
  destruct t as [[|] [w i]];unfold affordable;cbn [fst snd];
    unfold PairTwoRows.probe in get;cbn [fst snd] in get;rewrite get.
  - rewrite (same _ (@PairTwoRows.omitted h k j w i mem)),andb_true_iff,!Nat.leb_le.
    apply filter_In in mem as [mem _]. apply PeakCount.member in mem as [len _].
    pose proof (proj1 (SupportWeight.sizes w)).
    pose proof (@AtlasPay.movement w i (bcut h k-weight w) (ccut h k-weight w)
      ltac:(lia) ltac:(lia)) as path.
    unfold GuardCover.readout,PeakBatch.ask,GuardFocus.probe. cbn [fst snd].
    rewrite !app_nil_r,(@TwinProbe.shift _ _ _ _ path u (bcut h k)). lia.
  - apply Nat.leb_le.
Qed.

Lemma above h k j u g t : DeepRoster.knows u (rows h k j) g ->
  val (point h) u<=bcut h k -> In t (short h k j) ->
  (feasible h k g t=true <-> val (high h k t) u<=ccut h k).
Proof.
  intros same cheap mem. pose proof (same _ (@PairTwoRows.recorded h k j t mem)) as get.
  destruct t as [[|] [w i]];unfold feasible;cbn [fst snd];
    unfold PairTwoRows.probe in get;cbn [fst snd] in get;rewrite get,Nat.leb_le.
  - reflexivity.
  - apply filter_In in mem as [mem _]. apply PeakCount.member in mem as [len _].
    exact (@AtlasPay.interpolate h k w i u len cheap).
Qed.

Definition wins h k j g :=
  existsb (fun t=>FilterBudget.keep (h+j) t && affordable h k g t) (MarkerCount.tickets h k).

Lemma low_read h k j u g : DeepRoster.knows u (rows h k j) g ->
  bcut h k<val (axis (h+j)) u ->
  (wins h k j g=true <-> TripleAsk.wins (h+k) (MarkerCount.tickets h k) u).
Proof.
  intros same costly. unfold wins. rewrite existsb_exists.
  change (TripleAsk.wins (h+k) (MarkerCount.tickets h k) u) with
    (exists t,In t (MarkerCount.tickets h k) /\ val (low h k t) u<=bcut h k).
  split;intros [t [mem ok]];exists t;split;try assumption.
  - apply andb_true_iff in ok as [keep ok].
    apply (@below h k j u g t same);[apply filter_In;split;[now apply PeakStep.inside|assumption]|exact ok].
  - pose proof (@PairTwoRows.removed h k j u t costly mem ok) as listed.
    rewrite andb_true_iff,(@below h k j u g t same listed).
    now apply filter_In in listed as [_ ->].
Qed.

Definition passes h k j y g :=
  (y<=?ccut h k) || existsb (feasible h k g) (short h k j).

Lemma high_read h k j u g : DeepRoster.knows u (rows h k j) g ->
  j<k -> route h k j u -> ~route h k k u -> val (point h) u<=bcut h k ->
  (passes h k j (val (axis (h+j)) u) g=true <-> hit h k u (ccut h k)).
Proof.
  intros same lt free blocked cheap. unfold passes.
  destruct (Nat.leb_spec (val (axis (h+j)) u) (ccut h k)) as [small|costly].
  - split;[intro;apply (@route_hit h k u _ j free);now rewrite side_base|reflexivity].
  - rewrite orb_false_l,existsb_exists,(@smaller h k j u lt costly). split.
    + intros [t [mem ok]]. exists (high h k t). split.
      * right. now apply in_map.
      * split;[now apply (@above h k j u g t same cheap mem)|].
        apply PeakStep.high. now apply filter_In in mem as [mem _].
    + intros (x & [<-|mem] & ok & _).
      * exfalso. apply blocked,constant.
        apply (@SignalRoute.local h k k u (S (ccut h k))). apply Nat.lt_succ_r. rewrite SignalRoute.last. exact ok.
      * apply in_map_iff in mem as (t & <- & use).
        exists t. split;[assumption|now apply (@above h k j u g t same cheap use)].
Qed.

Definition test h k j y (g:FilterReuse.oracle) :=
  (g []=?0) && (if g (point h)<=?bcut h k then passes h k j y g else wins h k j g).

Theorem read h k j u g : vlevel_wf (width h k) u -> DeepRoster.knows u (rows h k j) g ->
  j<k -> route h k j u -> ~route h k k u -> bcut h k<val (axis (h+j)) u ->
  (test h k j (val (axis (h+j)) u) g=true <-> total h k u).
Proof.
  intros wf same lt free blocked costly. unfold test.
  assert (path:routes h k u) by (exists j;split;[lia|assumption]).
  rewrite (@DepthRay.reduce h k u wf path),andb_true_iff,Nat.eqb_eq,
    (same [] (or_introl eq_refl)),(same (point h) (or_intror (or_introl eq_refl))).
  destruct (Nat.leb_spec (val (point h) u) (bcut h k)) as [cheap|expensive].
  - now rewrite (@high_read h k j u g same lt free blocked cheap).
  - now rewrite (@low_read h k j u g same costly).
Qed.

Print Assumptions below.
Print Assumptions above.
Print Assumptions low_read.
Print Assumptions high_read.
Print Assumptions read.
