(** Eight fixed queries decide total collapse for a marker and an outside
    coordinate. At the high cut only the pulse and one marker probe can
    survive an expensive free outside line. *)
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

From Joint Require Import TwinProbe TwinRows.

(** A free marker line pays the second cut after a first hit.
    On either free side, an expensive base rules out the other
    side's simultaneous use with it. *)
Lemma marker u : vlevel_wf 4 u -> val [] u=0 -> hit 1 2 u 5 -> route 1 2 2 u ->
  hit 1 2 u 6.
Proof.
  intros wf zero lo flat.
  destruct (le_dec (val (GuardLimit.point 1) u) 5) as [ok|costly].
  - apply (@route_hit 1 2 u _ 2 flat). rewrite top_base. lia.
  - assert (rank:GuardRank.rank 1 2 (env (1+2) u (out 1 2))).
    { apply (@GuardRank.reach 1 2 u wf). exact (conj zero lo). }
    apply (proj2 (proj1 (@top_iff 1 2 u wf)
      (proj2 (@PeakSpectrum.partial 1 2 u wf ltac:(unfold width;lia)) rank))).
Qed.

Definition via m u j := route 1 2 j u /\
  (val (line 1 2 j (4+m)) u<=6 \/ affordable 6 u (map target (highs m))).

Lemma from_side m u j : j<2 -> via m u j -> hit 1 2 u 6 /\ (axes 1 2 u \/ routes 1 2 u).
Proof.
  intros lt [flat [small|good]];split;try (right;exists j;split;[lia|assumption]).
  - apply (@route_hit 1 2 u _ j flat). now rewrite <-(proj1 (constant _ _ _ _) flat (4+m)).
  - exact (@high_enough u m good).
Qed.

Lemma escape m u : vlevel_wf 4 u -> val [] u=0 -> hit 1 2 u 5 ->
  (hit 1 2 u 6 /\ (axes 1 2 u \/ routes 1 2 u) <->
   axes 1 2 u \/ route 1 2 2 u \/ via m u 0 \/ via m u 1).
Proof.
  intros wf zero lo. split.
  - intros [hi [ax|[j [le flat]]]];[now left|].
    destruct (Nat.eq_dec j 2) as [->|ne];[right;now left|].
    assert (lt:j<2) by lia. right.
    assert (choice:route 1 2 2 u \/ via m u j).
    { destruct (le_dec (val (axis (1+j)) u) 6) as [cheap|costly].
      - right. split;[assumption|left]. rewrite (proj1 (constant _ _ _ _) flat (4+m)).
        now rewrite side_base by assumption.
      - destruct (@high_hit u m j lt ltac:(lia) hi) as [yes|ok];[now left|].
        right. split;auto. }
    assert (j=0 \/ j=1) by lia. destruct H as [->| ->];tauto.
  - intros [ax|[mark|[a|b]]].
    + split;[now apply axis_hit|auto].
    + split;[now apply marker|right;exists 2;auto].
    + exact (@from_side m u 0 ltac:(lia) a).
    + exact (@from_side m u 1 ltac:(lia) b).
Qed.

Lemma free u : axes 1 2 u <->
  val [1] u=0 \/ val [0;1;0;0] u=0 \/ val [0;0;1;0] u=0.
Proof.
  assert (a:val [0;1;0;0] u=val (axis 1) u)
    by (apply SignalRoute.ext;intros [|[|[|[|[|i]]]]];reflexivity).
  assert (b:val [0;0;1;0] u=val (axis 2) u)
    by (apply SignalRoute.ext;intros [|[|[|[|[|i]]]]];reflexivity).
  rewrite a,b. split.
  - intros (i & lt & off). assert (i=0 \/ i=1 \/ i=2) by lia. destruct H as [->|[->| ->]];auto.
  - intros [off|[off|off]];[exists 0|exists 1|exists 2];split;try assumption;lia.
Qed.

Definition side m (g:FilterReuse.oracle) j :=
  (g (line 1 2 j (4+m)) <? 4+m) &&
   ((g (line 1 2 j (4+m)) <=? 6) || passes 6 g (highs m)).
Definition decide m (g:FilterReuse.oracle) :=
  (g []=?0) && (passes 5 g (lows m) &&
   (((g [1]=?0) || ((g [0;1;0;0]=?0) || (g [0;0;1;0]=?0))) ||
    ((g (line 1 2 2 (4+m)) <? 4+m) || (side m g 0 || side m g 1)))).

Local Ltac seen := repeat first [left;reflexivity|right].

Theorem correct m u g : vlevel_wf 4 u -> depth u+2<=4+m ->
  DeepRoster.knows u (probes m) g -> (decide m g=true <-> total 1 2 u).
Proof.
  intros wf dep same.
  assert (ray:forall j,j<=2 -> (g (line 1 2 j (4+m))<4+m <-> route 1 2 j u)).
  { intros j le. rewrite same.
    - symmetry. apply ray_test. pose proof (@DepthSmall.bases 1 2 u wf j le). lia.
    - assert (j=0 \/ j=1 \/ j=2) by lia. destruct H as [->|[->| ->]];seen. }
  unfold decide,side. repeat rewrite andb_true_iff || rewrite orb_true_iff.
  rewrite !Nat.eqb_eq,!Nat.leb_le,!Nat.ltb_lt,
    (@decode 5 u _ _ _ same (low_rows m)),!(@decode 6 u _ _ _ same (high_rows m)),
    <-(low_hit u m),(ray 0 ltac:(lia)),(ray 1 ltac:(lia)),(ray 2 ltac:(lia)),
    (@classify 1 2 u wf).
  rewrite !same by seen. rewrite <-free.
  change (S (width 1 2)) with 5. change (S 5) with 6.
  split;intros [z [lo rest]];split;[assumption| |assumption|];split;try assumption.
  - now apply (proj2 (@escape m u wf z lo)).
  - exact (proj1 (@escape m u wf z lo) rest).
Qed.

Theorem reads D : 6<=D ->
  works 1 2 D (probes (D-2)) (fun rs=>decide (D-2) (DeepRoster.lookup (probes (D-2)) rs)).
Proof.
  intros deep u wf dep. exact (@correct (D-2) u _ wf ltac:(lia) (@DeepRoster.replay (probes (D-2)) u)).
Qed.

Lemma shape D : 6<=D ->
  length (probes (D-2))=29 /\ WinnerHeight.bounded (S (S D)) (probes (D-2)).
Proof.
  intro deep. split;[reflexivity|]. unfold probes,WinnerHeight.bounded.
  repeat first [apply line_ok;lia | constructor | lia].
Qed.

Theorem enough D n H : 6<=D -> 29<=n -> S (S D)<=H -> fixed 1 2 D n H.
Proof.
  intros deep count height. destruct (shape deep) as [len low].
  set (qs:=probes (D-2)) in *.
  set (f:=fun rs=>decide (D-2) (DeepRoster.lookup qs rs)).
  exists (qs++repeat [] (n-length qs)),(fun rs=>f (firstn (length qs) rs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
    generalize (n-length qs) as m. intro m. induction m;[constructor|].
    constructor;[constructor|assumption].
  - intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>val x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
    exact (@reads D deep u wf dep).
Qed.

Print Assumptions marker.
Print Assumptions from_side.
Print Assumptions escape.
Print Assumptions free.
Print Assumptions correct.
Print Assumptions reads.
Print Assumptions shape.
Print Assumptions enough.
