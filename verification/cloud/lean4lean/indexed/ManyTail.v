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
From Joint Require Import ManyRaw.

Definition tail k j l := wire k j l :: map (high k j l) (short 1 k j).
Lemma test x r : SidePack.separates x r=true <-> val x (fst r)<>val x (snd r).
Proof. unfold SidePack.separates. now rewrite negb_true_iff,Nat.eqb_neq. Qed.
Lemma stays x u r : SideWeight.evicts u x r=false <->
    val x (fst r)=val x u /\ val x (snd r)=val x u.
Proof. unfold SideWeight.evicts. now rewrite negb_false_iff,andb_true_iff,!Nat.eqb_eq. Qed.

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

Definition count := length (filter sep (tail k j l)).
Local Abbreviation f := (floors k l x b c c).

Lemma same g : (forall u, g (u,ManyWorld.base k j l)=sep (u,ManyWorld.base k j l)) ->
  length (filter g (tail k j l))=count.
Proof.
  intro eq. unfold count. f_equal. apply filter_ext_in.
  intros p [<-|mem];[apply eq|]. apply in_map_iff in mem as [t [<- _]]. apply eq.
Qed.

Lemma loss_count : length (filter loss (tail k j l))=count.
Proof.
  apply same. intro u. unfold SideWeight.evicts,SidePack.separates. cbn [fst snd].
  now rewrite Nat.eqb_refl,andb_true_r.
Qed.

Lemma high_seen t : sep (high k j l t)=true -> PeakPack.seen 1 k t x.
Proof.
  rewrite test. unfold high,ManyWorld.base. cbn [fst snd]. rewrite !value.
  intro diff. apply (@seen k j x t). intro eq. now rewrite eq in diff.
Qed.

Lemma spare t : sep (high k j l t)=true -> sep (wire k j l)=false.
Proof.
  intro hit. apply high_seen,PeakPack.spare in hit.
  unfold SidePack.separates,wire,ManyWorld.base,coat,core. cbn [fst snd vlevel_eval].
  now rewrite hit,Nat.eqb_refl.
Qed.

Lemma single : count<=1.
Proof.
  pose proof (NoDup_filter (FilterBudget.keep (1+j)) (PeakCount.distinct 1 k)) as nd.
  fold (short 1 k j) in nd.
  set (ps:=filter (fun t=>sep (high k j l t)) (short 1 k j)).
  assert (eq:filter sep (map (high k j l) (short 1 k j))=map (high k j l) ps).
  { unfold ps. generalize (short 1 k j). intro ts. induction ts as [|t ts ih];[reflexivity|].
    cbn [filter map]. rewrite ih. now destruct (sep (high k j l t)). }
  assert (uniq:NoDup ps) by apply (NoDup_filter _ nd).
  assert (hit:forall t, In t ps -> sep (high k j l t)=true).
  { intros t mem. now apply filter_In in mem as [_ on]. }
  unfold count,tail. cbn [filter]. rewrite eq.
  destruct ps as [|t [|s rest]].
  - destruct (sep (wire k j l));cbn [length map];lia.
  - rewrite (spare (hit t (or_introl eq_refl))). cbn [length map];lia.
  - assert (t=s) by exact (PeakPack.same (high_seen (hit t (or_introl eq_refl)))
      (high_seen (hit s (or_intror (or_introl eq_refl))))).
    subst s. inversion uniq. exfalso. apply H1. now left.
Qed.

Lemma none : (forall t,In t (short 1 k j) -> sep (high k j l t)=false) ->
    sep (wire k j l)=false -> count=0.
Proof.
  intros idle quiet. unfold count. destruct (filter sep (tail k j l)) as [|p ps] eqn:es;[reflexivity|].
  assert (mem:In p (filter sep (tail k j l))) by (rewrite es;now left).
  apply filter_In in mem as [[<-|mem] on];[congruence|].
  apply in_map_iff in mem as [t [<- hit]]. now rewrite idle in on.
Qed.

Lemma shield : R<=f -> count=0.
Proof.
  intro low. apply none.
  - intros t _. pose proof (@gap k j l jl ll ne x t).
    unfold SidePack.separates,high,ManyWorld.base. cbn [fst snd].
    rewrite !value,negb_false_iff,Nat.eqb_eq. lia.
  - assert (le:raw (GuardDrop.drop 1 k)<=R).
    { unfold core,PeakEdit.ref. cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct G;lia. }
    unfold SidePack.separates,wire,ManyWorld.base. cbn [fst snd].
    rewrite !value,negb_false_iff,Nat.eqb_eq. lia.
Qed.

Lemma away : 0<Y -> count=0.
Proof.
  intro live. apply none.
  - intros t mem. unfold SidePack.separates,high,ManyWorld.base. cbn [fst snd].
    now rewrite !value,(@ManyRaw.free k j l jl ll ne x t mem live),Nat.eqb_refl.
  - unfold SidePack.separates,wire,ManyWorld.base. cbn [fst snd].
    now rewrite !value,(@ManyRaw.release k j l jl ll ne x live),Nat.eqb_refl.
Qed.
End Fixed.
Print Assumptions test.
Print Assumptions stays.
Print Assumptions same.
Print Assumptions loss_count.
Print Assumptions high_seen.
Print Assumptions spare.
Print Assumptions single.
Print Assumptions none.
Print Assumptions shield.
Print Assumptions away.
