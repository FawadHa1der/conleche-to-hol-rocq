(** Four possible second-round lists. Each reads only the first-round
    pair of naturals and obeys the budget even for impossible replies. *)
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
From Joint Require TripleAsk TripleRow TriplePack DepthRay DepthRows WindowExact WindowExactCount.
From Joint Require PairOneSide.

Definition batch := (list (list nat) * (list nat -> bool))%type.
Definition result (b:batch) u := snd b (answer (fst b) u).
Definition fits h q (b:batch) :=
  length (fst b)<=amount h /\ WinnerHeight.bounded q (fst b).

Definition bare h : batch :=
  (map axis (seq 0 (h+1)),existsb (Nat.eqb 0)).
Definition origin : batch := ([[]],fun rs=>hd 1 rs=?0).
Definition rows h q y :=
  DepthRows.rows h 1 (h+1) q (fun _=>y) (TriplePack.indices 1) (MarkerCount.tickets h 1).
Definition marked h q y : batch :=
  ([]::rows h q y, fun rs=>(hd 1 rs=?0) && existsb (fun z=>z<=?bcut h) (List.tl rs)).
Definition pool_rows h := map (fun z=>lo h z) (pool h).
Definition outside h y : batch :=
  ([]::point h::pool_rows h, fun rs=>(hd 1 rs=?0) &&
   (((nth 1 rs 0<=?bcut h) && (y<=?ccut h)) || existsb (fun z=>z<=?bcut h) (List.tl (List.tl rs)))).

Definition choose h q y m :=
  if (q<=?y) && (q<=?m) then bare h else
  if (m<=?bcut h) || (y<=?bcut h) then origin else
  if m<?q then marked h q y else outside h y.

Lemma shape h q y m : 0<h -> bcut h<=q -> fits h q (choose h q y m).
Proof.
  intros pos cap. pose proof (@PairOneSide.room h pos) as enough.
  assert (one:1<=2^(h-1)) by (change (2^0<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  unfold choose.
  destruct ((q<=?y)&&(q<=?m)).
  - unfold bare,fits. cbn [fst]. split.
    + rewrite length_map,length_seq. nia.
    + apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- _]]. apply axis_ok;lia.
  - destruct ((m<=?bcut h)||(y<=?bcut h)).
    + unfold origin,fits. cbn [fst length]. split;[lia|repeat constructor].
    + destruct (m<?q).
      * unfold marked,fits. cbn [fst length]. split.
        -- pose proof (@DepthRows.price h 1 (h+1) q (fun _=>y) _ _
             (@TriplePack.all_fit h 1 pos)) as cost.
           unfold TriplePack.indices in cost. rewrite length_seq,MarkerCount.count in cost.
           exact cost.
        -- constructor;[constructor|]. apply JointDeepRows.rows_ok. exact cap.
      * unfold outside,fits,pool_rows. cbn [fst length]. split.
        -- rewrite length_map,WinnerCount.count. lia.
        -- constructor;[constructor|]. constructor.
           ++ rewrite GuardLimit.point_eq. apply repeat_ok;lia.
           ++ apply Forall_forall. intros x m'. apply in_map_iff in m' as [z [<- _]].
              unfold GuardCover.readout,GuardFocus.probe. rewrite app_nil_r.
              apply JointDeepRows.focus_ok;lia.
Qed.

Lemma bare_read h u : result (bare h) u=true <-> axes h 1 u.
Proof.
  unfold result,bare,answer,axes. cbn [fst snd].
  rewrite existsb_exists,map_map. split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
  - intros [i [lt free]]. exists (val (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite free.
Qed.

Lemma origin_read u : result origin u=true <-> val [] u=0.
Proof. apply Nat.eqb_eq. Qed.

Lemma marked_read h q u : 0<h -> h+1<q ->
  (result (marked h q (val (line h 1 0 q) u)) u=true <->
   val [] u=0 /\ TripleAsk.wins (h+1) (MarkerCount.tickets h 1) u).
Proof.
  intros pos gap. set (y:=val (line h 1 0 q) u).
  assert (seen:DepthRows.known h 1 q u (fun _=>y)).
  { intros j lt. replace j with 0 by lia. reflexivity. }
  rewrite (@DepthRows.exchange h 1 (h+1) q u _ _ _ ltac:(lia) gap
    (@TriplePack.all_fit h 1 pos) seen).
  unfold marked,result,answer,TripleAsk.found. cbn [fst snd map hd List.tl].
  rewrite andb_true_iff,Nat.eqb_eq,existsb_exists. apply and_iff_compat_l.
  split.
  - intros [v [mem hit]]. apply in_map_iff in mem as [x [<- m]].
    exists x. split;[exact m|now apply Nat.leb_le].
  - intros [x [m hit]]. exists (val x u). split;[apply in_map_iff;now exists x|now apply Nat.leb_le].
Qed.

Lemma outside_read h y u : result (outside h y) u=true <->
  val [] u=0 /\ ((val (point h) u<=bcut h /\ y<=ccut h) \/ pure h u).
Proof.
  unfold outside,result,answer,pool_rows. cbn [fst snd map hd List.tl nth].
  rewrite andb_true_iff,Nat.eqb_eq,orb_true_iff,andb_true_iff,!Nat.leb_le.
  apply and_iff_compat_l,or_iff_compat_l.
  unfold pure. rewrite existsb_exists,map_map. split.
  - intros [v [mem hit]]. apply in_map_iff in mem as [z [<- m]].
    exists z. split;[exact m|now apply Nat.leb_le].
  - intros [z [m hit]]. exists (val (lo h z) u). split;[|now apply Nat.leb_le].
    apply in_map_iff. now exists z.
Qed.

Print Assumptions shape.
Print Assumptions bare_read.
Print Assumptions origin_read.
Print Assumptions marked_read.
Print Assumptions outside_read.
