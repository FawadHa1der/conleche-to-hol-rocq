(** Keep the point, residual rows and outside anchors. These suffice for
    the free-axis test even when both mixed rows per side are replaced. *)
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

Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount := MarkerSplit.charge.
From Joint Require Import TripleRow TripleShape TriplePack.
From Joint Require PeakSplit.
Local Abbreviation budget h k := (S (width h k)).
Local Abbreviation limit h k := (S (S (budget h k))).
Local Abbreviation low := GuardCover.readout.
Local Abbreviation tags := MarkerCount.tickets.
Local Abbreviation oracle := FilterReuse.oracle.

Definition plain_rows h k :=
  point h :: map (low h k) (rest h k (indices k) (tags h k)) ++
             map (fun j=>low h k (solo h k j)) (indices k).

Definition flagged h k x v := (v=?0) && (0 <? val x (peak (h+k))).
Definition wins h k x v := (v<=?budget h k) && (budget h k <? val x (out h k)).
Definition scan qs (g:oracle) (test:list nat->nat->bool) :=
  existsb (fun x=>test x (g x)) qs.
Definition knows u qs (g:oracle) := forall x, In x qs -> g x=val x u.

Lemma subset h k : 0<h -> incl (plain_rows h k) (GuardCover.batch h k).
Proof.
  intros pos x [<-|mem];[now left|]. right.
  apply in_app_iff in mem as [m|m];apply in_map_iff in m as [y [<- listed]];apply in_map.
  - apply TriplePack.inside in listed. tauto.
  - apply in_seq in listed. apply (@low_member h k y pos ltac:(lia)). now left.
Qed.

Lemma split_row h k x : In x (GuardCover.batch h k) ->
  In x (plain_rows h k) \/
  exists j, In j (indices k) /\
    (x=low h k (sidewin h k j) \/ x=low h k (pulsewin h k j)).
Proof.
  intros [<-|mem];[left;now left|]. apply in_map_iff in mem as [t [<- listed]].
  destruct (in_dec PeakSplit.eqtag t (blocks h k (indices k))) as [hit|miss].
  - apply in_flat_map in hit as [j [m [<-|[<-|[<-|[]]]]]].
    + left. right. apply in_or_app. right. apply in_map_iff. now exists j.
    + right;exists j;auto.
    + right;exists j;auto.
  - left. right. apply in_or_app. left. apply in_map,TriplePack.inside;tauto.
Qed.

Theorem reuse h k u g : 0<h -> knows u (plain_rows h k) g ->
  (scan (plain_rows h k) g (flagged h k)=true <-> axes h k u).
Proof.
  intros pos same. unfold scan,flagged. rewrite existsb_exists. split.
  - intros [x [mem yes]]. rewrite same,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in yes by assumption.
    destruct yes as [off live].
    destruct (@GuardFocus.attain (h+k) x 1 ltac:(lia) live) as [i [idx on]].
    exists i. split;[pose proof (WinnerFocus.size idx);now rewrite code_length in H|].
    pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ on)). lia.
  - intro ax. apply (proj2 (@FilterReuse.precost h k u (fun x=>val x u) pos
      ltac:(intros x _;reflexivity))) in ax.
    unfold FilterReuse.free in ax. rewrite existsb_exists in ax.
    destruct ax as (x & mem & yes).
    destruct (@split_row h k x mem) as [ask|(j & m & eq)].
    + exists x. split;[assumption|now rewrite same].
    + assert (lt:j<k) by (apply in_seq in m;lia).
      assert (live:0<nth (h+j) x 0).
      { destruct eq as [->| ->];apply (@enabled h k j (h+k) lt);cbn [block In];auto;lia. }
      set (y:=low h k (solo h k j)).
      assert (ask:In y (plain_rows h k)) by (right;apply in_or_app;right;apply in_map_iff;now exists j).
      exists y. split;[exact ask|]. rewrite same,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt by assumption.
      rewrite andb_true_iff,Nat.eqb_eq in yes.
      assert (off:val (axis (h+j)) u=0).
      { pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ live)). lia. }
      split.
      * change (val (row (h+k) (solo h k j)) u=0). rewrite plain by assumption.
        now apply (proj1 (@axis_test u (h+j) (S (h+k)) ltac:(lia))).
      * pose proof (@enabled h k j (h+k) lt (solo h k j) (or_introl eq_refl) ltac:(lia)) as on.
        exact (Nat.lt_le_trans _ _ _ on (@peak_lower (h+k) y (h+j) ltac:(lia))).
Qed.

Fixpoint lookup (qs:list (list nat)) (rs:list nat) (x:list nat) :=
  match qs,rs with
  | y::ys,z::zs=>if list_eq_dec Nat.eq_dec x y then z else lookup ys zs x
  | _,_=>0
  end.

Lemma replay qs u : knows u qs (lookup qs (answer qs u)).
Proof.
  induction qs as [|y ys ih];intros x mem;[contradiction|].
  cbn [answer map lookup]. destruct (list_eq_dec Nat.eq_dec x y) as [->|ne];[reflexivity|].
  apply ih. destruct mem;congruence || assumption.
Qed.

Lemma recovers h k u g : 0<h -> knows u (plain_rows h k) g ->
  (hit h k u (budget h k) <->
   scan (plain_rows h k) g (wins h k)=true \/
   exists j,In j (indices k) /\
     (leap u (out h k) (budget h k) (low h k (sidewin h k j)) \/
      leap u (out h k) (budget h k) (low h k (pulsewin h k j)))).
Proof.
  intros pos same. unfold hit,scan,wins. rewrite GuardCover.sufficient,existsb_exists.
  split.
  - intros (x & mem & good). destruct (@split_row h k x mem) as [ask|(j & m & eq)].
    + left;exists x;split;[assumption|].
      rewrite same,andb_true_iff,Nat.leb_le,Nat.ltb_lt by assumption. exact good.
    + right. exists j. split;[assumption|]. destruct eq;subst x;auto.
  - intros [(x & m & yes)|(j & m & yes)].
    + exists x. split;[now apply subset|].
      rewrite same,andb_true_iff,Nat.leb_le,Nat.ltb_lt in yes by assumption. exact yes.
    + apply in_seq in m. destruct yes as [yes|yes].
      * exists (low h k (sidewin h k j)). split;[|assumption].
        right;apply in_map,(@low_member h k j pos ltac:(lia)). right;now left.
      * exists (low h k (pulsewin h k j)). split;[|assumption].
        right;apply in_map,(@low_member h k j pos ltac:(lia)). right;right;now left.
Qed.

Print Assumptions subset.
Print Assumptions split_row.
Print Assumptions reuse.
Print Assumptions replay.
Print Assumptions recovers.
