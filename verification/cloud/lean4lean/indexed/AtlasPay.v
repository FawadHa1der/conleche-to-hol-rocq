(** Decode both cut tests on shared exterior supports. On the interior
    supports the marker point bounds every binary query, so a single
    low winner suffices whenever the high test matters. *)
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

Lemma movement w i x y : 0<x -> x<=y -> forall r,
  TwinProbe.motion (y-x) (nth r (focus w i x) 0)
    (nth r (binary w) 0) (nth r (focus w i y) 0).
Proof.
  intros pos le r. unfold binary,TwinProbe.motion. rewrite !TripleRow.coord.
  destruct (in_dec _ _ _),(r=?i),(r=?0);lia.
Qed.

Definition paid h k D b (g:FilterReuse.oracle) w i :=
  if MenuMasks.mixed h k w then
    (g (binary w)<=?b) && (g (winner h k D w i)<=?b+(delay h k D w i-(b-weight w)))
  else g (winner h k D w i)<=?b.

Lemma exterior h k D b u g w i : ccut h k<=D ->
  DeepRoster.knows u (probes h k D) g ->
  length w=width h k -> PeakCount.live h k w -> In i (positions w) ->
  (b=bcut h k /\ skipn (S k) w<>repeat true h \/
   b=ccut h k /\ firstn k (List.tl w)<>repeat true k) ->
  (paid h k D b g w i=true <-> val (GuardFocus.probe b w i) u<=b) /\
  (g (winner h k D w i)=0 <-> val (GuardFocus.probe b w i) u=0).
Proof.
  intros deep same len live win eligible.
  assert (member:In w (MenuMasks.masks h k)) by (apply MenuMasks.member;tauto).
  destruct (@outer h k D w i member win) as [query aux].
  unfold GuardFocus.probe,paid. rewrite app_nil_r,(same _ query).
  destruct (MenuMasks.mixed h k w) eqn:mix.
  - rewrite (same _ (aux eq_refl)),andb_true_iff,!Nat.leb_le.
    pose proof (proj1 (SupportWeight.sizes w)).
    assert (bounds:0<b-weight w /\ b-weight w<=delay h k D w i).
    { unfold delay. rewrite mix. destruct (i=?h+k);lia. }
    pose proof (@movement w i (b-weight w) (delay h k D w i)
      (proj1 bounds) (proj2 bounds)) as path.
    split;[symmetry;exact (@TwinProbe.shift _ _ _ _ path u b)|].
    symmetry. exact (proj2 (@TwinProbe.compatible _ _ _ _ path u)).
  - assert (d:delay h k D w i=b-weight w).
    { unfold delay. rewrite mix. unfold MenuMasks.mixed,MenuMasks.different in *.
      destruct (list_eq_dec _ (skipn _ _) _),(list_eq_dec _ (firstn _ _) _);
        destruct eligible as [[-> ne]|[-> ne]];try reflexivity;try contradiction;discriminate. }
    unfold winner. now rewrite d,Nat.leb_le.
Qed.

Lemma interpolate h k w i u : length w=h -> val (point h) u<=bcut h k ->
  (val (low h k (false,(w,i))) u<=bcut h k <->
   val (high h k (false,(w,i))) u<=ccut h k).
Proof.
  intros len cheap.
  assert (base:val (binary w) u<=val (point h) u).
  { apply GuardLimit.monotone. intro r. unfold binary. rewrite TripleRow.coord.
    destruct (in_dec Nat.eq_dec r (positions w)) as [hit|];[|lia].
    rewrite GuardLimit.point_eq.
    assert (lt:r<length (repeat 1 h)) by (rewrite repeat_length;pose proof (WinnerFocus.size hit);lia).
    now rewrite (nth_indep _ _ 1 lt),nth_repeat;destruct (r=?0). }
  pose proof (proj1 (SupportWeight.sizes w)).
  pose proof (@movement w i (bcut h k-weight w) (ccut h k-weight w)
    ltac:(unfold width;lia) ltac:(lia)) as path.
  unfold GuardCover.readout,PeakBatch.ask,GuardFocus.probe. cbn [fst snd].
  rewrite !app_nil_r,(@TwinProbe.shift _ _ _ _ path u (bcut h k)).
  unfold width in *. lia.
Qed.

Definition cut h k D b (g:FilterReuse.oracle) (t:MarkerCount.tag) :=
  if fst t then paid h k D b g (fst (snd t)) (snd (snd t))
  else g (low h k t)<=?bcut h k.

Definition silent h k D (g:FilterReuse.oracle) (t:MarkerCount.tag) :=
  if fst t then g (winner h k D (fst (snd t)) (snd (snd t)))=?0
  else g (low h k t)=?0.

Lemma ordinary h k D u g t : ccut h k<=D ->
  DeepRoster.knows u (probes h k D) g -> In t (MarkerCount.tickets h k) ->
  (cut h k D (bcut h k) g t=true <-> val (low h k t) u<=bcut h k) /\
  (silent h k D g t=true <-> val (low h k t) u=0).
Proof.
  intros deep same mem. destruct t as [[|] [w i]];apply MarkerCount.listed in mem;
    unfold cut,silent;cbn [fst snd];rewrite Nat.eqb_eq.
  - apply WindowExactCount.listed in mem as [len [[gap live] win]].
    exact (@exterior h k D _ u g w i deep same len live win (or_introl (conj eq_refl gap))).
  - apply WinnerLower.label in mem as [len [_ win]].
    rewrite Nat.leb_le.
    assert (eq:forall x y b:nat,x=y -> (x<=b <-> y<=b) /\ (x=0 <-> y=0)) by (intros;subst;tauto).
    exact (eq _ _ (bcut h k) (same _ (@inner h k D w i len win))).
Qed.

Lemma selected h k D u g j t : ccut h k<=D ->
  DeepRoster.knows u (probes h k D) g -> j<k -> val (point h) u<=bcut h k ->
  In t (FilterBudget.short h k j) ->
  (cut h k D (ccut h k) g t=true <-> val (high h k t) u<=ccut h k).
Proof.
  intros deep same lt cheap mem. apply filter_In in mem as [mem keep].
  destruct t as [[|] [w i]];apply PeakCount.member in mem;unfold cut;cbn [fst snd].
  - destruct mem as [len [live win]].
    assert (gap:firstn k (List.tl w)<>repeat true k).
    { apply (@MenuMasks.full h k w j len lt). intro hit. apply FilterCount.here in hit.
      unfold FilterBudget.keep in keep. cbn [fst snd andb] in keep.
      rewrite hit in keep. discriminate. }
    exact (proj1 (@exterior h k D _ u g w i deep same len live win (or_intror (conj eq_refl gap)))).
  - destruct mem as [len win]. rewrite Nat.leb_le. pose proof (same _ (@inner h k D w i len win)) as p.
    transitivity (val (low h k (false,(w,i))) u<=bcut h k).
    { assert (eq:forall x y b:nat,x=y -> (x<=b <-> y<=b)) by (intros;subst;tauto).
      exact (eq _ _ (bcut h k) p). }
    exact (@interpolate h k w i u len cheap).
Qed.

Definition passes h k D (g:FilterReuse.oracle) j :=
  existsb (cut h k D (ccut h k) g) (FilterBudget.short h k j).

Lemma pure h k D u g j : ccut h k<=D ->
  DeepRoster.knows u (probes h k D) g -> j<k -> val (point h) u<=bcut h k ->
  (passes h k D g j=true <-> CensusEscape.pure h k j u).
Proof.
  intros deep same lt cheap. unfold passes,CensusEscape.pure. rewrite existsb_exists.
  split;intros [t [mem ok]];exists t;split;try assumption;
    now apply (@selected h k D u g j t deep same lt cheap mem).
Qed.

Print Assumptions movement.
Print Assumptions exterior.
Print Assumptions interpolate.
Print Assumptions ordinary.
Print Assumptions selected.
Print Assumptions pure.
