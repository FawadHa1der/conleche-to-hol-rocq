(** A fixed list of physical probes. A mixed support gets one binary
    query shared by all winners. Delaying its signal winner to D+2
    lets the same query serve as a ray test on two-element supports. *)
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

Definition binary w := focus w 0 1.
Definition delay h k D w i :=
  if MenuMasks.mixed h k w then
    if i=?h+k then S (S D) else ccut h k - weight w
  else if MenuMasks.different (skipn (S k) w) (repeat true h)
       then bcut h k - weight w else ccut h k - weight w.
Definition winner h k D w i := focus w i (delay h k D w i).
Definition block h k D w :=
  (if MenuMasks.mixed h k w then [binary w] else []) ++
  map (winner h k D w) (positions w).
Definition probes h k D :=
  [] :: point h :: line h k k (S (S D)) ::
  map (fun z=>low h k (false,z)) (pool h) ++ flat_map (block h k D) (MenuMasks.masks h k).

Lemma blocks h k D ws :
  length (flat_map (block h k D) ws)=MenuMasks.sum h k ws.
Proof.
  induction ws as [|w ws ih];[reflexivity|]. cbn [flat_map MenuMasks.sum].
  rewrite length_app,ih. unfold block,MenuMasks.fee. rewrite length_app,length_map,number.
  destruct (MenuMasks.mixed h k w);cbn [length];lia.
Qed.

Theorem shape h k D : ccut h k<=D ->
  length (probes h k D)=MenuMasks.total h k /\ WinnerHeight.bounded (S (S D)) (probes h k D).
Proof.
  intro deep. unfold probes. split.
  - cbn [length]. rewrite length_app,length_map,WinnerCount.count,blocks.
    unfold MenuMasks.total. lia.
  - constructor;[constructor|]. constructor;[rewrite GuardLimit.point_eq;apply repeat_ok;lia|].
    constructor;[apply line_ok;lia|]. apply Forall_app. split;apply Forall_forall;intros x mem.
    + apply in_map_iff in mem as [z [<- _]]. unfold GuardCover.readout,GuardFocus.probe.
      rewrite app_nil_r. apply JointDeepRows.focus_ok;lia.
    + apply in_flat_map in mem as [w [_ found]]. unfold block in found.
      apply in_app_or in found as [base|win].
      * destruct (MenuMasks.mixed h k w);[destruct base as [<-|[]]|contradiction].
        apply JointDeepRows.focus_ok;lia.
      * apply in_map_iff in win as [i [<- _]]. apply JointDeepRows.focus_ok;[lia|].
        unfold delay. destruct (MenuMasks.mixed h k w),(i=?h+k),(MenuMasks.different (skipn (S k) w) (repeat true h));lia.
Qed.

Lemma inner h k D w i : length w=h -> In i (positions w) ->
  In (low h k (false,(w,i))) (probes h k D).
Proof.
  intros len win. right;right;right. apply in_or_app. left.
  apply in_map_iff. exists (w,i). split;[reflexivity|].
  unfold pool. now rewrite found,lengths.
Qed.

Lemma outer h k D w i : In w (MenuMasks.masks h k) -> In i (positions w) ->
  In (winner h k D w i) (probes h k D) /\
  (MenuMasks.mixed h k w=true -> In (binary w) (probes h k D)).
Proof.
  intros member win. split;[|intro mix];right;right;right;apply in_or_app;right;
    apply in_flat_map;exists w;split;try assumption;unfold block;apply in_or_app.
  - right. now apply in_map.
  - left. now rewrite mix;left.
Qed.

Definition ray h k j D := focus (TripleRow.mask h k j true) (h+k) (S (S D)).

Lemma recorded h k D j : 0<h -> 2<=k -> j<k -> In (ray h k j D) (probes h k D).
Proof.
  intros pos many lt. set (w:=TripleRow.mask h k j true).
  assert (occupied:positions w=[h+k;h+j]) by (unfold w;now rewrite TripleRow.members).
  assert (win:In (h+k) (positions w)) by (rewrite occupied;now left).
  pose proof (@TripleRow.listed h k j true (h+k) pos lt win) as listed.
  unfold TripleRow.token in listed. fold w in listed.
  apply MarkerCount.listed in listed. apply WindowExactCount.listed in listed as [len [ok _]].
  unfold window in ok. destruct ok as [gap live].
  assert (member:In w (MenuMasks.masks h k)) by (apply MenuMasks.member;auto).
  assert (mix:MenuMasks.mixed h k w=true).
  { apply MenuMasks.mix. split;[|assumption].
    apply (@MenuMasks.full h k w (if j=?0 then 1 else 0));[assumption| |rewrite occupied];
      destruct (Nat.eqb_spec j 0);cbn [In];intuition lia. }
  pose proof (proj1 (@outer h k D w (h+k) member win)) as query.
  unfold winner,delay in query. rewrite mix,Nat.eqb_refl in query. exact query.
Qed.

Lemma signal h k D j u : j<k -> val (ray h k j D) u=val (line h k j (S (S D))) u.
Proof.
  intro lt. apply SignalRoute.ext. intro r. unfold ray.
  rewrite TripleRow.coord,TripleRow.members,side by assumption.
  destruct (in_dec _ _ _),(Nat.eqb_spec r (h+j)),(Nat.eqb_spec r (h+k));cbn [In] in *;intuition lia.
Qed.

Print Assumptions blocks.
Print Assumptions shape.
Print Assumptions inner.
Print Assumptions outer.
Print Assumptions recorded.
Print Assumptions signal.
