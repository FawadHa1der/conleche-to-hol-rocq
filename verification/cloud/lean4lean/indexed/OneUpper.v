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

From Joint Require FilterBudget PeakBatch.
From Joint Require PeakStep PeakInterpolate PeakCount FilterCount WinnerLower DeepRoster.
Local Abbreviation bcut h := (S (width h 1)).
Local Abbreviation ccut h := (S (bcut h)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount h := (MarkerSplit.charge h 1).
Local Abbreviation lo h z := (GuardCover.readout h 1 (false,z)).
Local Abbreviation hi h z := (PeakBatch.ask h 1 (false,z)).
From Joint Require Import OneUpperCore.

Definition extra h := map (fun i=>lo h (repeat true h,i)) (seq 0 h).

Definition probes h D :=
  [] :: line h 1 0 (S (S D)) :: line h 1 1 (S (S D)) ::
  GuardCover.batch h 1 ++ extra h.

Definition paid h (f:FilterReuse.oracle) :=
  existsb (fun z=>f (lo h z)<=?bcut h) (pool h).

Lemma recorded h D z : In z (pool h) -> In (lo h z) (probes h D).
Proof.
  destruct z as [w i]. unfold pool. rewrite found,lengths. intros [len listed].
  right;right;right. apply in_or_app.
  destruct (list_eq_dec Bool.bool_dec w (repeat true h)) as [eq|other].
  - right. subst w. unfold extra. apply in_map_iff. exists i. split;[reflexivity|].
    apply in_seq. pose proof (WinnerFocus.size listed). lia.
  - left;right. apply in_map. apply MarkerCount.listed,WinnerLower.label. auto.
Qed.

Lemma measured h D u g : DeepRoster.knows u (probes h D) g ->
   (paid h g=true <-> pure h u).
Proof.
  intro same. unfold paid,pure. rewrite existsb_exists.
  split;intros [z [m test]];exists z;split;try assumption.
  - now rewrite same,Nat.leb_le in test by exact (@recorded h D z m).
  - now rewrite same,Nat.leb_le by exact (@recorded h D z m).
Qed.

Definition decide h D (g:FilterReuse.oracle) :=
  let q:=S (S D) in
  (g []=?0) && (FilterReuse.passes h 1 g &&
    (FilterReuse.free h 1 g || ((g (line h 1 1 q)<?q) ||
      ((g (line h 1 0 q)<?q) &&
       ((bcut h<?g (point h)) || ((g (line h 1 0 q)<=?ccut h) || paid h g)))))).

Lemma decode h D u g : 0<h -> vlevel_wf (width h 1) u -> depth u<=D ->
  DeepRoster.knows u (probes h D) g ->
  (decide h D g=true <-> total h 1 u).
Proof.
  intros pos wf dep same.
  assert (old:FilterReuse.agrees h 1 u g).
  { intros x mem. apply same. right;right;right. now apply in_or_app;left. }
  assert (zero:g []=val [] u) by (apply same;now left).
  assert (unit:g (point h)=val (point h) u) by (apply old;now left).
  set (q:=S (S D)).
  assert (side:g (line h 1 0 q)=val (line h 1 0 q) u) by (apply same;right;now left).
  assert (mark:g (line h 1 1 q)=val (line h 1 1 q) u) by (apply same;right;right;now left).
  assert (ray:forall j,j<=1 -> (route h 1 j u <-> val (line h 1 j q) u<q)).
  { intros j le. apply ray_test. pose proof (@DepthSmall.bases h 1 u wf j le). unfold q;lia. }
  unfold decide. fold q.
  repeat rewrite andb_true_iff || rewrite orb_true_iff.
  rewrite zero,unit,side,mark,Nat.eqb_eq,!Nat.leb_le,!Nat.ltb_lt,
    (@FilterReuse.low_test h 1 u _ old),(@FilterReuse.precost h 1 u _ pos old),
    (@measured h D u _ same),<-(ray 1 ltac:(lia)),<-(ray 0 ltac:(lia)),
    (@classify h 1 u wf).
  split;intros [z [cut yes]];split;[exact z| |exact z|];split;try assumption;
    now apply (@escape h u q wf z cut).
Qed.

Theorem reads h D : 0<h ->
  works h 1 D (probes h D) (fun rs=>decide h D (DeepRoster.lookup (probes h D) rs)).
Proof.
  intros pos u wf dep. exact (@decode h D u _ pos wf dep (@DeepRoster.replay (probes h D) u)).
Qed.

Theorem shape h D : ccut h<=D ->
  length (probes h D)=amount h+h+4 /\ WinnerHeight.bounded (S (S D)) (probes h D).
Proof.
  intro deep. unfold probes. split.
  - cbn [length]. unfold extra. rewrite length_app,GuardCover.size,length_map,length_seq. lia.
  - constructor;[constructor|]. constructor;[apply line_ok;lia|].
    constructor;[apply line_ok;lia|]. apply Forall_app. split.
    + constructor.
      * rewrite GuardLimit.point_eq. apply repeat_ok;lia.
      * apply Forall_forall. intros x mem. apply in_map_iff in mem as [t [<- _]].
        unfold GuardCover.readout,GuardFocus.probe. rewrite app_nil_r. apply JointDeepRows.focus_ok;lia.
    + apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- _]].
      unfold GuardCover.readout,GuardFocus.probe. rewrite app_nil_r. apply JointDeepRows.focus_ok;lia.
Qed.

Theorem enough h D n H : 0<h -> ccut h<=D -> amount h+h+4<=n -> S (S D)<=H ->
  fixed h 1 D n H.
Proof.
  intros pos deep count height. destruct (@shape h D deep) as [len small].
  set (qs:=probes h D) in *. set (f:=fun rs=>decide h D (DeepRoster.lookup qs rs)).
  exists (qs++repeat [] (n-length qs)),(fun rs=>f (firstn (length qs) rs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - apply Forall_app. split;[exact (WinnerHeight.monotone height small)|].
    generalize (n-length qs) as m. intro m. induction m;[constructor|].
    constructor;[constructor|assumption].
  - intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>val x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
    exact (@reads h D pos u wf dep).
Qed.

Print Assumptions recorded.
Print Assumptions measured.
Print Assumptions decode.
Print Assumptions reads.
Print Assumptions shape.
Print Assumptions enough.
