(** On a single outside coordinate, a free outside line above the
    high cut eliminates every mixed support. Reuse the low probes
    on the proper marker supports. *)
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

Lemma triple w i a : 0<a -> forall j,
  nth j (focus w i 1) 0<=nth j (repeat 1 (length w)) 0 /\
  PeakInterpolate.triple (nth j (focus w i 1) 0) (nth j (focus w i a) 0)
    (nth j (focus w i (S a)) 0).
Proof.
  intro pos. induction w as [|z w ih].
  - intros [|j];cbn;unfold PeakInterpolate.triple;lia.
  - intro j. cbn [focus length].
    replace (S (length w)) with (length w + 1) by lia. rewrite repeat_app.
    destruct (lt_dec j (length w)).
    + rewrite !app_nth1 by (rewrite ?WinnerFocus.width,?repeat_length;lia). exact (ih j).
    + rewrite !app_nth2 by (rewrite ?WinnerFocus.width,?repeat_length;lia).
      rewrite !WinnerFocus.width,repeat_length.
      destruct (j-length w) as [|[|r]];destruct z,(length w=?i);
        cbn;unfold PeakInterpolate.triple;lia.
Qed.

Lemma pool_ticket h w i : In (w,i) (pool h) <->
  In (false,(w,i)) (PeakCount.tickets h 1).
Proof. unfold pool. rewrite found,lengths,PeakCount.member. reflexivity. Qed.

Lemma interpolate h u z : val (point h) u<=bcut h -> In z (pool h) ->
  (val (lo h z) u<=bcut h <-> val (hi h z) u<=ccut h).
Proof.
  destruct z as [w i]. intros cheap mem. apply pool_ticket in mem.
  pose proof (@PeakStep.near h 1 _ u mem) as up.
  split;[lia|]. intro small.
  apply PeakCount.member in mem. destruct mem as [len _].
  pose proof (proj1 (SupportWeight.sizes w)).
  set (a:=bcut h-weight w).
  assert (path:=@triple w i a ltac:(unfold a,width;lia)).
  assert (base:val (focus w i 1) u<=val (point h) u).
  { rewrite GuardLimit.point_eq,<-len. apply GuardLimit.monotone. intro j. apply path. }
  pose proof (@PeakInterpolate.strict u _ _ _ (fun j=>proj2 (path j))) as rise.
  unfold GuardCover.readout,PeakBatch.ask,GuardFocus.probe in *. cbn [fst snd] in *.
  rewrite !app_nil_r in *.
  replace (ccut h-weight w) with (S a) in small by (unfold a,width;lia).
  fold a. lia.
Qed.

Lemma only_markers h t : In t (FilterBudget.short h 1 0) ->
  exists z,t=(false,z) /\ In z (pool h).
Proof.
  destruct t as [[|] [w i]];unfold FilterBudget.short;rewrite filter_In;intros [mem keep].
  - apply PeakCount.member in mem as [len [live _]].
    unfold FilterBudget.keep in keep. cbn [fst snd andb] in keep.
    assert (yes:FilterCount.present (h+0) w=true).
    { apply FilterCount.here. unfold PeakCount.live in live.
      destruct w as [|a [|[|] w]];cbn [length] in len;unfold width in len;try lia;try contradiction.
      cbn [positions]. destruct a;cbn [In];intuition lia. }
    rewrite yes in keep. discriminate.
  - exists (w,i). split;[reflexivity|now apply pool_ticket].
Qed.

Definition pure h u := exists z, In z (pool h) /\ val (lo h z) u<=bcut h.

Lemma high h u : val (point h) u<=bcut h -> ccut h<val (axis (h+0)) u ->
  ~route h 1 1 u -> (hit h 1 u (ccut h) <-> pure h u).
Proof.
  intros cheap costly blocked. rewrite (@smaller h 1 0 u ltac:(lia) costly).
  split.
  - intros (x & [<-|mem] & ok & _).
    + exfalso. apply blocked,constant.
      apply (@SignalRoute.local h 1 1 u (S (ccut h))). apply Nat.lt_succ_r. exact ok.
    + apply in_map_iff in mem as (t & <- & use).
      destruct (@only_markers h t use) as (z & -> & listed).
      exists z. split;[assumption|]. now apply (@interpolate h u z cheap listed).
  - intros (z & mem & yes).
    exists (hi h z). split.
    + right. apply in_map. apply filter_In. split;[destruct z;now apply pool_ticket|reflexivity].
    + split;[now apply (@interpolate h u z cheap mem)|].
      apply PeakStep.high. destruct z;now apply pool_ticket.
Qed.

Lemma escape h u q : vlevel_wf (width h 1) u -> val [] u=0 -> hit h 1 u (bcut h) ->
  (hit h 1 u (ccut h) /\ (axes h 1 u \/ routes h 1 u) <->
   axes h 1 u \/ route h 1 1 u \/
   route h 1 0 u /\ (bcut h<val (point h) u \/ val (line h 1 0 q) u<=ccut h \/ pure h u)).
Proof.
  intros wf zero lo.
  assert (lift:bcut h<val (point h) u -> hit h 1 u (ccut h)).
  { intro large. assert (rank:GuardRank.rank h 1 (env (h+1) u (out h 1))).
    { apply (@GuardRank.reach h 1 u wf). exact (conj zero lo). }
    apply (proj2 (proj1 (@top_iff h 1 u wf)
      (proj2 (@PeakSpectrum.partial h 1 u wf large) rank))). }
  assert (price:route h 1 0 u -> val (line h 1 0 q) u=val (axis (h+0)) u).
  { intro flat. rewrite (proj1 (constant _ _ _ _) flat q).
    exact (@side_base h 1 0 u ltac:(lia)). }
  assert (dec:route h 1 1 u \/ ~route h 1 1 u) by (unfold route;cbv zeta;destruct (le_dec (val (line h 1 1 (S (val (line h 1 1 0) u))) u) (val (line h 1 1 0) u));auto).
  assert (mark:route h 1 1 u -> hit h 1 u (ccut h)).
  { intro yes. destruct (le_dec (val (point h) u) (bcut h)) as [ok|no].
    - apply (@route_hit h 1 u _ 1 yes). rewrite top_base. lia.
    - apply lift;lia. }
  split.
  - intros [hi [ax|[j [lt flat]]]];[auto|].
    assert (j=1 \/ j=0) by lia. destruct H as [->| ->];[auto|].
    destruct dec as [yes|blocked];[auto|]. right;right. split;[assumption|].
    rewrite (price flat).
    destruct (le_dec (val (point h) u) (bcut h)) as [ok|highp];[|left;lia].
    destruct (le_dec (val (axis (h+0)) u) (ccut h)) as [free|costly];[auto|right;right].
    now apply (proj1 (@high h u ok ltac:(lia) blocked)).
  - intros [ax|[marker|[side rest]]].
    + split;[now apply axis_hit|auto].
    + split;[now apply mark|right;exists 1;auto].
    + split;[|right;exists 0;auto].
      destruct dec as [yes|blocked];[now apply mark|].
      destruct (le_dec (val (point h) u) (bcut h)) as [ok|highp];[|apply lift;lia].
      rewrite (price side) in rest.
      destruct (le_dec (val (axis (h+0)) u) (ccut h)) as [free|costly].
      * apply (@route_hit h 1 u _ 0 side). now rewrite side_base by lia.
      * apply (proj2 (@high h u ok ltac:(lia) blocked)). intuition lia.
Qed.

Print Assumptions triple.
Print Assumptions pool_ticket.
Print Assumptions interpolate.
Print Assumptions only_markers.
Print Assumptions high.
Print Assumptions escape.
