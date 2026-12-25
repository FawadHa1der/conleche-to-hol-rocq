(** The remaining two-round question is confined to one marker,
    at least two outside coordinates, depth at least U+2 and no
    spare query. In this case any successful first round already
    identifies the hidden outside coordinate on the hard family. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine MarkerSplit DepthFloor FlatFixed
  RangeTotal SignalCap Phases PhaseSpectrum PhaseBoundary PhaseExact PhasePriceExact
  GuardLimit PairForce PairForceCount PairForceFirst PairForceInjective PairForceCover.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation cost := RangeTotal.cost.
Local Abbreviation cap := SignalCap.cap.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation amount := MarkerSplit.charge.

Definition open_case h k D n H :=
  h=1 /\ 2<=k /\ S (S (width h k))<=D /\ n=cost h k D /\ cap h k D<=H.

Theorem spectrum h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  ~open_case h k D n H ->
  (PhaseExact.two h k P n H <-> cost h k D<=n /\ cap h k D<=H).
Proof.
  intros inc lim closed. unfold open_case in closed.
  destruct (Nat.eq_dec D (S (width h k))) as [edge|other].
  - destruct (Nat.eq_dec h 1) as [pos|not_one],(le_dec 2 k) as [many|few];
      try (apply (@PhaseSpectrum.two h k D P inc lim n H);left;unfold PhaseSpectrum.residual;lia).
    subst D. destruct (@PhaseExact.budgets h k (S (width h k)) ltac:(lia) ltac:(lia) ltac:(lia))
      as [price height]. rewrite price,height.
    exact (@PhaseBoundary.rectangle h k n H P ltac:(lia) ltac:(lia) inc lim).
  - split.
    + intro ok. apply (proj1 (@PhaseSpectrum.three h k D P inc lim n H)).
      rewrite (@PhaseExact.thrice h k D n H P inc lim). apply Phases.embed.
      now rewrite <-(@PhaseExact.twice h k D n H P inc lim).
    + intros [len ht]. apply (proj2 (@PhaseSpectrum.two h k D P inc lim n H
        ltac:(unfold PhaseSpectrum.residual;lia))). auto.
Qed.

Theorem restrictions k D n H (P:VLevel->Prop)
  (xs:list (list nat)) (ys:list nat->list (list nat)) (read:list nat->list nat->bool) :
  open_case 1 k D n H -> (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  bounded H xs -> (forall rs,length xs+length (ys rs)<=n /\ bounded H (ys rs)) ->
  (forall u,vlevel_wf (width 1 k) u -> P u ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> PeakMachine.total 1 k u)) ->
  ~In (GuardLimit.point 1) xs /\
  (forall j,j<k -> length (filter (PairForceCount.extra 1 k j) xs)<=2) /\
  forall i j,i<k -> j<k ->
    (answer xs (PairForce.hard 1 k i)=answer xs (PairForce.hard 1 k j) -> i=j) /\
    (PairForceCover.absent 1 i xs -> PairForceCover.absent 1 j xs -> i=j).
Proof.
  intros (_ & many & deep & bill & _) inc lim short budget ok.
  assert (len:n<=amount 1 k+2) by
    (rewrite bill,(proj1 (@PhaseExact.budgets 1 k D ltac:(lia) ltac:(lia) ltac:(lia)));lia).
  assert (valid:forall u,vlevel_wf (width 1 k) u -> depth u<=D ->
    let rs:=answer xs u in read rs (answer (ys rs) u)=true <-> PeakMachine.total 1 k u).
  { intros u wf dep. specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (@inc _ (DepthFloor.pad_depth dep))).
    cbv zeta in *. rewrite !FlatFixed.pad,(@DepthFloor.pad_total 1 k D u wf) in ok. exact ok. }
  assert (room:forall rs,length xs+length (ys rs)<=n) by (intro rs;apply budget).
  split.
  - intro mem. assert (up:PhasePriceExact.upfront 1 k P n H) by (exists xs,ys,read;auto).
    pose proof (@PhasePriceExact.necessary 1 k D n H P ltac:(lia) ltac:(lia) ltac:(lia) inc up).
    lia.
  - split.
    + intros j lt. exact (@PairForceFirst.first k j D n xs ys read lt deep len room valid).
    + intros i j il jl. split.
      * exact (@PairForceInjective.injective k i j D n xs ys read il jl deep len room valid).
      * exact (@PairForceCover.unique k i j D n xs ys read il jl deep len room valid).
Qed.

Print Assumptions spectrum.
Print Assumptions restrictions.
