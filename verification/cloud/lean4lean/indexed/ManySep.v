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

From Joint Require PairForce PairForceCount TripleRow TripleShape SidePack SideWeight.
From Joint Require Import ManyWorld.
From Joint Require ManyTags.
From Joint Require Import ManyRaw ManyTail.

(** Move a common bound through the guards. Keeping max terms
    opaque here avoids a case split for every nested maximum. *)
Lemma join a u b v n : a<=Nat.max n b -> u<=Nat.max n v ->
  Nat.max a u<=Nat.max n (Nat.max b v).
Proof. lia. Qed.
Lemma push a b y n : a<=Nat.max n b ->
  vlevel_imax_nat a y <= Nat.max n (vlevel_imax_nat b y).
Proof. unfold vlevel_imax_nat. destruct y;lia. Qed.
Section Fixed.
Variables (k j l:nat).
Hypotheses (jl:j<k) (ll:l<k) (ne:j<>l).
Local Abbreviation d := (width 1 k).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation ref := (PeakEdit.ref 1 k).
Local Abbreviation cut := (PeakEdit.change 1 k).
Local Abbreviation paint := (coat k j l).
Variable x:list nat.
Local Abbreviation M := (nth 0 x 0).
Local Abbreviation Y := (nth (1+j) x 0).
Local Abbreviation Z := (nth (1+l) x 0).
Local Abbreviation T := (nth (1+k) x 0).
Local Abbreviation raw u := (val x (core k j u)).
Local Abbreviation R := (raw ref).
Local Abbreviation G := (val x (other (1+k) (1+j))).
Local Abbreviation B := (val x (ManyWorld.base k j l)).
Local Abbreviation sep := (SidePack.separates x).
Local Abbreviation loss := (SideWeight.evicts (ManyWorld.base k j l) x).

Local Abbreviation f := (floors k l x b c c).
Local Abbreviation U := (raw (cut (mark k l))).
Local Abbreviation V := (raw (cut (low k l false))).
Local Abbreviation W := (raw (cut (low k l true))).
Local Abbreviation a := (origin k j l).
Local Abbreviation e := (ManyWorld.price k j l).
Local Abbreviation w := (west k j l).
Local Abbreviation r := (east k j l).

Lemma shift m z p m' z' p' n : m'<=Nat.max n m -> z'<=Nat.max n z -> p'<=Nat.max n p ->
    floors k l x m' z' p'<=Nat.max n (floors k l x m z p).
Proof. intros. unfold floors. apply join;[apply push|apply join;[apply push|apply push,push]];assumption. Qed.

Lemma compare m z p m' z' p' u :
    m<=m'<=c -> z<=z'<=c -> p<=p'<=c ->
    Nat.max u (floors k l x m z p)<>Nat.max u (floors k l x m' z' p') ->
    u<c /\ floors k l x m z p<c.
Proof.
  intros mb zb pb. pose proof (@shift m z p m' z' p' c ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (@shift m' z' p' m z p 0 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma tall m z p u : m<=c -> z<=c -> p<=c -> c<=u ->
  Nat.max u (floors k l x m z p)=Nat.max u f.
Proof.
  intros. pose proof (@shift m z p b c c c ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (@shift b c c m z p c ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma small m z p : floors k l x m z p<c ->
  (m=c -> M=0) /\ (z=c -> Z=0) /\ (p=c -> Z=0 \/ T=0).
Proof.
  unfold floors. intros lt. apply Nat.max_lub_lt_iff in lt as [a h].
  apply Nat.max_lub_lt_iff in h as [g i]. unfold vlevel_imax_nat in *.
  split;[destruct M;lia|]. split;[destruct Z;lia|]. destruct T,Z;lia.
Qed.

Lemma clear : M=0 \/ Z=0 -> U=R.
Proof.
  intro off. destruct (Nat.eq_dec U R);[assumption|].
  destruct (@marked k j l ll x n). lia.
Qed.

Lemma change_a : sep a=true -> M=0 /\ Z=0 /\ R=0.
Proof.
  rewrite test. unfold origin,GuardRaise.shift,high. cbn [vlevel_eval fst snd]. rewrite value.
  intro different. assert (off:f<=0) by lia.
  unfold floors in off. rewrite !Nat.max_lub_iff in off. destruct off as [m [z _]].
  unfold vlevel_imax_nat in m,z.
  assert (em:M=0) by (destruct M;lia). assert (ez:Z=0) by (destruct Z;lia).
  rewrite <-(clear (or_introl em)). lia.
Qed.

Lemma change_e : sep e=true -> 0<M /\ Z=0 /\ R<=b.
Proof.
  rewrite test. unfold ManyWorld.price,high. cbn [fst snd]. rewrite !value.
  intro diff. destruct (@compare b c c c c c U ltac:(lia) ltac:(lia) ltac:(lia) diff) as [le tiny].
  pose proof (proj1 (proj2 (small tiny)) eq_refl) as off.
  assert (M<>0) by (intro no;apply diff;unfold floors;now rewrite no).
  rewrite <-(clear (or_intror off)). lia.
Qed.

Lemma change_w : sep w=true -> M=0 /\ 0<Z /\ T=0 /\ R<=c.
Proof.
  rewrite test. unfold west. cbn [fst snd]. rewrite !value.
  intro diff. destruct (@compare c b c c c c V ltac:(lia) ltac:(lia) ltac:(lia) diff) as [le tiny].
  destruct (small tiny) as [m [_ zt]].
  assert (Z<>0) by (intro no;apply diff;unfold floors;now rewrite no).
  pose proof (@gap k j l jl ll ne x (low k l false)). lia.
Qed.

Lemma change_r : sep r=true -> M=0 /\ 0<Z /\ 0<T /\ R<=c.
Proof.
  rewrite test. unfold east. cbn [fst snd]. rewrite !value.
  intro diff. destruct (@compare c 0 b c 0 c W ltac:(lia) ltac:(lia) ltac:(lia) diff) as [le tiny].
  destruct (small tiny) as [m _].
  assert (Z<>0) by (intro no;apply diff;unfold floors;now rewrite no).
  assert (T<>0) by (intro no;apply diff;unfold floors;now rewrite no).
  pose proof (@gap k j l jl ll ne x (low k l true)). lia.
Qed.

Definition fee (u:bool) := if u then 1 else 0.
Lemma cons_count (g:VLevel*VLevel->bool) p ps :
  length (filter g (p::ps))=fee (g p)+length (filter g ps).
Proof. cbn [filter]. now destruct (g p). Qed.

Theorem one : length (filter sep (pairs k j l))<=1.
Proof.
  change (length (filter sep (a::e::w::r::tail k j l))<=1).
  pose proof (@single k j l jl ll ne x) as one.
  pose proof (@shield k j l jl ll ne x) as hide.
  assert (m:0<M -> b<=f) by (unfold floors,vlevel_imax_nat;destruct M;lia).
  assert (z:0<Z -> c<=f) by (unfold floors,vlevel_imax_nat;destruct Z;lia).
  rewrite !cons_count. fold (count k j l x).
  destruct (sep a) eqn:ha, (sep e) eqn:he, (sep w) eqn:hw, (sep r) eqn:hr;
    cbn [fee]; try apply change_a in ha;try apply change_e in he;
    try apply change_w in hw;try apply change_r in hr;lia.
Qed.
End Fixed.
Print Assumptions join.
Print Assumptions push.
Print Assumptions shift.
Print Assumptions compare.
Print Assumptions tall.
Print Assumptions small.
Print Assumptions clear.
Print Assumptions change_a.
Print Assumptions change_e.
Print Assumptions change_w.
Print Assumptions change_r.
Print Assumptions cons_count.
Print Assumptions one.
