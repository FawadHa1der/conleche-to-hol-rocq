(** Distinct absent coordinates require distinct adaptive paths.
    The three tickets on j and j+signal all survive on the i-path.
    The j-path can afford only two such probes after deletion. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
From Joint Require Import PeakCuts.
Local Unset Lia Cache.
From Joint Require Import SignalRoute FlatList.
From Joint Require SignalRouteGame PeakEdit PeakPack PeakRepair PeakBatch PeakCount PeakMachine
  FilterHit DeepLower DeepPoint DepthFloor OutsideLow.
From Joint Require OutsideHigh FilterBudget FilterCount DepthTotal.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation short := FilterBudget.short.
From Joint Require PairForce PairForceCount TripleRow TripleShape PeakStep.

Fixpoint omit u (xs:list (list nat)) :=
  match xs with
  | []=>[]
  | x::ys=>if val x u=?0 then ys else
      match ys with []=>[] | _::_=>x::omit u ys end
  end.

Lemma probes n (a:machine n) u : GuardBudget.probes a u=omit u (transcript a u).
Proof.
  induction a as [b|n x next ih];[reflexivity|]. cbn [GuardBudget.probes transcript omit].
  destruct (val x u=?0);[reflexivity|].
  destruct n;pose proof (HiddenCount.size (next (val x u)) u) as len;
    specialize (ih (val x u));destruct (transcript (next (val x u)) u);
    cbn [length] in len;try lia;congruence.
Qed.

Lemma silent h k i xs : i<k ->
  (val xs (PairForce.hard h k i)=0 <-> val xs (peak (h+k))=0).
Proof.
  intro lt. pose proof (@outside_le h k (h+k) xs ltac:(lia)).
  pose proof (@outer_lower h k xs i lt).
  destruct (bounds (h+k) (h+i) xs) as (le & _ & hit).
  unfold PairForce.hard,OutsideHigh.cover. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (Nat.eq_dec (val xs (peak (h+k))) 0) as [zero|pos].
  - assert (off:val xs (outside h k)=0) by lia.
    assert (unit:nth (h+i) xs 0=0) by lia.
    assert (rest:val xs (other (h+k) (h+i))=0) by lia.
    rewrite off,unit,rest. lia.
  - destruct (val xs (other (h+k) (h+i))), (nth (h+i) xs 0);lia.
Qed.

Lemma common h k i j xs : i<k -> j<k ->
  omit (PairForce.hard h k i) xs=omit (PairForce.hard h k j) xs.
Proof.
  intros il jl. induction xs as [|x xs ih];[reflexivity|]. cbn [omit].
  pose proof (@silent h k i x il). pose proof (@silent h k j x jl).
  destruct (Nat.eqb_spec (val x (PairForce.hard h k i)) 0),
    (Nat.eqb_spec (val x (PairForce.hard h k j)) 0);try tauto;now rewrite ih.
Qed.

Lemma touched h k j t xs : j<k -> In t (TripleShape.block h k j) ->
  PeakPack.seen h k t xs -> PairForceCount.extra h k j xs=true.
Proof.
  intros lt mem diff. unfold PairForceCount.extra. apply orb_true_iff. left.
  apply Nat.ltb_lt. apply (@FilterBudget.row (width h k)).
  destruct mem as [<-|[<-|[<-|[]]]];unfold TripleRow.solo,TripleRow.sidewin,
    TripleRow.pulsewin,TripleRow.token in diff;
    apply PeakPack.region in diff as [_ [mask _]];
    rewrite mask,TripleRow.members by exact lt;cbn [In];auto.
Qed.

Lemma triple h k i j D n (a:machine n) :
  0<h -> i<k -> j<k -> i<>j -> ccut h k<=D -> DepthTotal.bounded h k D a ->
  3<=length (filter (PairForceCount.extra h k j)
    (GuardBudget.probes a (PairForce.hard h k i))).
Proof.
  intros pos il jl ne deep ok. change 3 with (length (TripleShape.block h k j)).
  apply (@WinnerCount.pack _ _ (PeakPack.seen h k) _ (@TripleShape.nodup h k j jl)).
  - intros t t' y _ _ v w. exact (PeakPack.same v w).
  - intros t mem.
    assert (tag:In t (short h k i)).
    { apply filter_In. split.
      - apply PeakStep.inside. exact (@TripleShape.low_member h k j pos jl t mem).
      - exact (@TripleShape.kept h k j i jl il ne t mem). }
    destruct (@PairForce.ticket h k i pos il D n a deep ok t tag) as (x & here & diff).
    assert (seen:PeakPack.seen h k t x) by exact (@PairForceCount.hidden h k i x _ diff).
    exists x. split;[|exact seen]. apply filter_In. split;[exact here|].
    exact (@touched h k j t x jl mem seen).
Qed.

Theorem distinct k i j D n (a:machine n) :
  i<k -> j<k -> ccut 1 k<=D -> n<=amount 1 k+2 -> DepthTotal.bounded 1 k D a ->
  transcript a (PairForce.hard 1 k i)=transcript a (PairForce.hard 1 k j) -> i=j.
Proof.
  intros il jl deep sharp ok eq. destruct (Nat.eq_dec i j) as [same|ne];[exact same|].
  pose proof (@triple 1 k i j D n a ltac:(lia) il jl ne deep ok) as large.
  pose proof (@PairForceCount.tight k j D n a jl deep ok sharp) as small.
  rewrite probes,eq,(@common 1 k i j _ il jl),<-probes in large. lia.
Qed.

Print Assumptions probes.
Print Assumptions silent.
Print Assumptions common.
Print Assumptions touched.
Print Assumptions triple.
Print Assumptions distinct.
