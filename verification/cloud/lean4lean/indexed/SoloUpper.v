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

From Joint Require FilterBudget PeakBatch.

Definition low u :=
  val [1] u<=4 \/ val [0;3] u<=4 \/ val [0;1;2] u<=4 \/ val [0;2;1] u<=4.

Lemma low_hit u : hit 1 1 u 4 <-> low u.
Proof.
  unfold hit,low. rewrite (@GuardCover.sufficient 1 1 u).
  change (GuardCover.batch 1 1) with [[1]; [0;3;0]; [0;1;2]; [0;2;1]].
  assert (zero:val [0;3;0] u=val [0;3] u) by
    (apply SignalRoute.ext;intros [|[|[|[|i]]]];reflexivity).
  split.
  - intros (x & [<-|[<-|[<-|[<-|[]]]]] & small & _); rewrite ?zero in small;tauto.
  - intros [a|[a|[a|a]]];[exists [1]|exists [0;3;0]|exists [0;1;2]|exists [0;2;1]];
      split;[now left| |right;now left| |right;right;now left| |right;right;right;now left|];
      split;[exact a| |now rewrite zero| |exact a| |exact a|];vm_compute;lia.
Qed.

Lemma free u : axes 1 1 u <-> val [1] u=0 \/ val [0;3] u=0.
Proof.
  change (val [0;3] u) with (val (spike 1 3) u).
  rewrite <-(@axis_test u 1 3 ltac:(lia)).
  split.
  - intros (i & lt & eq). assert (i=0 \/ i=1) by lia. destruct H as [-> | ->];auto.
  - intros [eq|eq];[exists 0|exists 1];split;try assumption;lia.
Qed.

Lemma high u : 5<val (axis 1) u -> ~route 1 1 1 u ->
  (hit 1 1 u 5 <-> val [4] u<=5).
Proof.
  intros costly blocked. rewrite (@smaller 1 1 0 u ltac:(lia) costly).
  change (FilterBudget.batch 1 1 0) with [[1;0;6];[4]].
  split.
  - intros (x & [<-|[<-|[]]] & cheap & _);[|exact cheap].
    exfalso. apply blocked,constant. apply (@SignalRoute.local 1 1 1 u 6). apply (proj2 (Nat.lt_succ_r _ 5)). exact cheap.
  - intro ok. exists [4]. split;[right;now left|]. split;[exact ok|vm_compute;lia].
Qed.

Lemma marker u : vlevel_wf 3 u -> val [] u=0 -> hit 1 1 u 4 -> route 1 1 1 u ->
  hit 1 1 u 5.
Proof.
  intros wf zero lo flat.
  destruct (le_dec (val (GuardLimit.point 1) u) 4) as [ok|costly].
  - apply (@route_hit 1 1 u _ 1 flat). rewrite top_base. lia.
  - assert (rank:GuardRank.rank 1 1 (env (1+1) u (out 1 1))).
    { apply (@GuardRank.reach 1 1 u wf). exact (conj zero lo). }
    apply (proj2 (proj1 (@top_iff 1 1 u wf)
      (proj2 (@PeakSpectrum.partial 1 1 u wf ltac:(unfold width;lia)) rank))).
Qed.

Lemma escape u q : vlevel_wf 3 u -> val [] u=0 -> hit 1 1 u 4 ->
  (hit 1 1 u 5 /\ (axes 1 1 u \/ routes 1 1 u) <->
   axes 1 1 u \/ route 1 1 1 u \/
   route 1 1 0 u /\ (val (line 1 1 0 q) u<=5 \/ val [4] u<=5)).
Proof.
  intros wf zero lo.
  assert (price:route 1 1 0 u -> val (line 1 1 0 q) u=val (axis 1) u).
  { intro flat. rewrite (proj1 (constant _ _ _ _) flat q).
    exact (@side_base 1 1 0 u ltac:(lia)). }
  split.
  - intros [hi [ax|[j [lt flat]]]];[auto|].
    assert (j=1 \/ j=0) by lia. destruct H as [->| ->];[auto|].
    destruct (lt_dec (val (line 1 1 1 (S (val (line 1 1 1 0) u))) u)
                     (S (val (line 1 1 1 0) u))) as [cheaper|expensive].
    + right;left. unfold route. cbv zeta. lia.
    + assert (blocked:~route 1 1 1 u) by (unfold route;cbv zeta;lia).
      right;right. split;[assumption|].
    rewrite (price flat).
    destruct (le_dec (val (axis 1) u) 5) as [ok|costly];[auto|right].
    now apply (proj1 (@high u ltac:(lia) blocked)).
  - intros [ax|[mark|[side [ok|small]]]].
    + split;[now apply axis_hit|auto].
    + split;[now apply marker|right;exists 1;auto].
    + split;[|right;exists 0;auto].
      apply (@route_hit 1 1 u _ 0 side). now rewrite <-(proj1 (constant _ _ _ _) side q).
    + split;[|right;exists 0;auto].
      exists [4]. split;[exact small|vm_compute;lia].
Qed.

Theorem decide D u : vlevel_wf 3 u -> depth u<=D ->
  let q:=S (S D) in
  (total 1 1 u <-> val [] u=0 /\ low u /\
   (val [1] u=0 \/ val [0;3] u=0 \/ val (line 1 1 1 q) u<q \/
    val (line 1 1 0 q) u<q /\ (val (line 1 1 0 q) u<=5 \/ val [4] u<=5))).
Proof.
  intros wf dep q.
  assert (ray:forall j,j<=1 -> (route 1 1 j u <-> val (line 1 1 j q) u<q)).
  { intros j le. apply ray_test. pose proof (@DepthSmall.bases 1 1 u wf j le).
    unfold q;lia. }
  rewrite (@classify 1 1 u wf),<-(low_hit u),<-(ray 0 ltac:(lia)),<-(ray 1 ltac:(lia)).
  change (S (width 1 1)) with 4. change (S 4) with 5.
  split;intros (zero & lo & rest);split;[assumption| |assumption|];split;try assumption.
  - rewrite (@escape u q wf zero lo),free in rest. tauto.
  - rewrite (@escape u q wf zero lo),free. tauto.
Qed.

Definition probes D :=
  [[];[1];[0;3];[0;1;2];[0;2;1];line 1 1 1 (S (S D));line 1 1 0 (S (S D));[4]].

Definition decode D (rs:list nat) :=
  match rs with
  | z::p::s::t::y::m::r::x::_ =>
    (z=?0) &&
    ((p<=?4) || (s<=?4) || (t<=?4) || (y<=?4)) &&
    ((p=?0) || (s=?0) || (m<?S (S D)) || ((r<?S (S D)) && ((r<=?5) || (x<=?5))))
  | _=>false
  end.

Theorem reads D : works 1 1 D (probes D) (decode D).
Proof.
  intros u wf dep. rewrite (@decide D u wf dep). unfold probes,answer,low.
  cbn [map decode].
  rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!orb_true_iff,
    !Nat.eqb_eq,!Nat.leb_le,!Nat.ltb_lt. tauto.
Qed.

Lemma shape D : 5<=D -> length (probes D)=8 /\ WinnerHeight.bounded (S (S D)) (probes D).
Proof.
  intro deep. split;[reflexivity|]. unfold probes,WinnerHeight.bounded.
  repeat first [apply line_ok;lia | constructor | lia].
Qed.

Theorem enough D n H : 5<=D -> 8<=n -> S (S D)<=H -> fixed 1 1 D n H.
Proof.
  intros deep count height. destruct (shape deep) as [len low].
  set (qs:=probes D) in *.
  exists (qs++repeat [] (n-length qs)),(fun rs=>decode D (firstn (length qs) rs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
    generalize (n-length qs) as m. intro m. induction m;[constructor|].
    constructor;[constructor|assumption].
  - intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>val x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
    exact (@reads D u wf dep).
Qed.

Print Assumptions low_hit.
Print Assumptions free.
Print Assumptions high.
Print Assumptions marker.
Print Assumptions escape.
Print Assumptions decide.
Print Assumptions reads.
Print Assumptions shape.
Print Assumptions enough.
