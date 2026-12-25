(** A single predetermined batch for all positive marker counts and
    at least two outside coordinates. Along a free outside line, only
    high tickets omitting that outside coordinate are needed. *)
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
From Joint Require Import AtlasRows AtlasPay.
From Joint Require AtlasRead CensusEscape.

Definition by_side h k D (g:FilterReuse.oracle) j :=
  let r:=g (ray h k j D) in
  (r<?S (S D)) && ((bcut h k<?g (point h)) || ((r<=?ccut h k) || passes h k D g j)).

Lemma side_test h k D u g j : 0<h -> 2<=k -> ccut h k<=D ->
  vlevel_wf (width h k) u -> depth u<=D ->
  DeepRoster.knows u (probes h k D) g -> j<k ->
  (by_side h k D g j=true <-> route h k j u /\
     (bcut h k<val (point h) u \/ val (line h k j (S (S D))) u<=ccut h k \/
        CensusEscape.pure h k j u)).
Proof.
  intros pos many deep wf dep same lt.
  assert (unit:g (point h)=val (point h) u) by (apply same;right;now left).
  assert (test:route h k j u <-> val (line h k j (S (S D))) u<S (S D)).
  { apply ray_test. pose proof (@DepthSmall.bases h k u wf j ltac:(lia)). lia. }
  unfold by_side.
  rewrite andb_true_iff,!orb_true_iff,!Nat.ltb_lt,Nat.leb_le,unit,
    (same _ (@recorded h k D j pos many lt)),(@signal h k D j u lt),<-test.
  destruct (le_dec (val (point h) u) (bcut h k)) as [cheap|highp].
  - now rewrite (@pure h k D u g j deep same lt cheap).
  - assert (bcut h k<val (point h) u) by lia. tauto.
Qed.

Lemma sides h k D u g : 0<h -> 2<=k -> ccut h k<=D ->
  vlevel_wf (width h k) u -> depth u<=D -> DeepRoster.knows u (probes h k D) g ->
  (existsb (by_side h k D g) (seq 0 k)=true <-> exists j,j<k /\ route h k j u /\
     (bcut h k<val (point h) u \/ val (line h k j (S (S D))) u<=ccut h k \/
        CensusEscape.pure h k j u)).
Proof.
  intros pos many deep wf dep same. rewrite existsb_exists. split.
  - intros [j [mem ok]]. apply in_seq in mem.
    exists j. split;[lia|]. now apply (@side_test h k D u g j pos many deep wf dep same ltac:(lia)).
  - intros [j [lt ok]]. exists j. split;[apply in_seq;lia|].
    now apply (@side_test h k D u g j pos many deep wf dep same lt).
Qed.

Definition decide h k D (g:FilterReuse.oracle) :=
  let q:=S (S D) in
  (g []=?0) &&
    (AtlasRead.passes h k (g (point h)) (cut h k D (bcut h k) g) &&
      (AtlasRead.free h k (g (point h)) (silent h k D g) ||
       ((g (line h k k q)<?q) || existsb (by_side h k D g) (seq 0 k)))).

Lemma decode h k D u g : 0<h -> 2<=k -> ccut h k<=D ->
  vlevel_wf (width h k) u -> depth u<=D -> DeepRoster.knows u (probes h k D) g ->
  (decide h k D g=true <-> total h k u).
Proof.
  intros pos many deep wf dep same.
  assert (zero:g []=val [] u) by (apply same;now left).
  assert (unit:g (point h)=val (point h) u) by (apply same;right;now left).
  set (q:=S (S D)).
  assert (mark:g (line h k k q)=val (line h k k q) u) by (apply same;right;right;now left).
  assert (test:route h k k u <-> val (line h k k q) u<q).
  { apply ray_test. pose proof (@DepthSmall.bases h k u wf k ltac:(lia)). unfold q;lia. }
  unfold decide. fold q. repeat rewrite andb_true_iff || rewrite orb_true_iff.
  rewrite zero,unit,mark,Nat.eqb_eq,Nat.ltb_lt,<-test,
    (@AtlasRead.affordable h k u _ (fun t m=>proj1 (@ordinary h k D u g t deep same m))),
    (@AtlasRead.zero h k u _ pos (fun t m=>proj2 (@ordinary h k D u g t deep same m))),
    (@sides h k D u g pos many deep wf dep same),(@classify h k u wf).
  split;intros [z [yes rest]];split;[exact z| |exact z|];split;try assumption;
    now apply (@CensusEscape.escape h k u q wf z yes).
Qed.

Theorem reads h k D : 0<h -> 2<=k -> ccut h k<=D ->
  works h k D (probes h k D) (fun rs=>decide h k D (DeepRoster.lookup (probes h k D) rs)).
Proof.
  intros pos many deep u wf dep.
  exact (@decode h k D u _ pos many deep wf dep (@DeepRoster.replay (probes h k D) u)).
Qed.

Theorem enough h k D n H :
  0<h -> 2<=k -> ccut h k<=D -> MenuMasks.total h k<=n -> S (S D)<=H ->
  fixed h k D n H.
Proof.
  intros pos many deep count height. destruct (@shape h k D deep) as [len small].
  set (qs:=probes h k D) in *. set (f:=fun rs=>decide h k D (DeepRoster.lookup qs rs)).
  exists (qs++repeat [] (n-length qs)),(fun rs=>f (firstn (length qs) rs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - apply Forall_app. split;[exact (WinnerHeight.monotone height small)|].
    generalize (n-length qs) as m. intro m. induction m;[constructor|].
    constructor;[constructor|assumption].
  - intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>val x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
    exact (@reads h k D pos many deep u wf dep).
Qed.

Print Assumptions side_test.
Print Assumptions sides.
Print Assumptions decode.
Print Assumptions reads.
Print Assumptions enough.
