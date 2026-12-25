(** Count and height together, including promises between exact
    depth and an upper bound. Padding preserves every batch choice. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine MarkerSplit DepthFloor FlatFixed DeepLower
  RangeTotal SignalCap Phases PhaseDeep PairOne PhaseSerial.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation amount := MarkerSplit.charge.

Definition two h k (P:VLevel->Prop) n H :=
  exists (first:list (list nat)) (next:list nat->list (list nat))
         (read:list nat->list nat->bool),
  bounded H first /\
  (forall rs,length first+length (next rs)<=n /\ bounded H (next rs)) /\
  forall u,vlevel_wf (width h k) u -> P u ->
    let rs:=answer first u in
    (read rs (answer (next rs) u)=true <-> total h k u).

Definition three h k (P:VLevel->Prop) n H :=
  exists (first:list (list nat)) (next:list nat->list (list nat))
         (last:list nat->list nat->list (list nat))
         (read:list nat->list nat->list nat->bool),
  bounded H first /\ (forall rs,bounded H (next rs)) /\
  (forall rs ss,length first+length (next rs)+length (last rs ss)<=n /\
    bounded H (last rs ss)) /\
  forall u,vlevel_wf (width h k) u -> P u ->
    let rs:=answer first u in let ss:=answer (next rs) u in
    (read rs ss (answer (last rs ss) u)=true <-> total h k u).

Section Promise.
Variables (h k D n H:nat) (P:VLevel->Prop).
Hypotheses (inc:forall u,depth u=D -> P u) (cap:forall u,P u -> depth u<=D).

Lemma twice : two h k P n H <-> Phases.two h k D n H.
Proof.
  split;intros (xs & ys & f & a & b & ok);exists xs,ys,f;
    split;[exact a| |exact a|];split;[exact b| |exact b|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (@inc _ (DepthFloor.pad_depth dep))).
    cbv zeta in *. rewrite !FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
  - apply ok;auto.
Qed.

Lemma thrice : three h k P n H <-> Phases.three h k D n H.
Proof.
  split;intros (xs & ys & zs & f & a & b & c & ok);exists xs,ys,zs,f;
    split;[exact a| |exact a|];split;[exact b| |exact b|];split;[exact c| |exact c|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (@inc _ (DepthFloor.pad_depth dep))).
    cbv zeta in *. rewrite !FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
  - apply ok;auto.
Qed.

Lemma separate qs (f:list nat->bool) : 0<h -> 0<k -> width h k<D ->
  (forall u,vlevel_wf (width h k) u -> P u -> (f (answer qs u)=true <-> total h k u)) ->
  amount h k+3<=length qs.
Proof.
  intros pos live deep ok. apply (@DeepLower.exact h k D qs f pos live deep). auto.
Qed.
End Promise.

Lemma budgets h k D : 0<h -> 0<k -> width h k<D ->
  RangeTotal.cost h k D=amount h k+2 /\ SignalCap.cap h k D=S (S D).
Proof.
  intros pos live deep. unfold RangeTotal.cost,SignalCap.cap.
  rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),(proj2 (Nat.eqb_neq (h+k) 1) ltac:(lia)),
    (proj2 (Nat.leb_gt D _ ) deep). now split.
Qed.

Theorem bounds h k D n H (P:VLevel->Prop) : 0<h -> 0<k -> width h k<D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (three h k P n H <-> amount h k+2<=n /\ S (S D)<=H) /\
  (two h k P n H -> amount h k+2<=n /\ S (S D)<=H) /\
  (amount h k+3<=n /\ S (S D)<=H -> two h k P n H).
Proof.
  intros pos live deep inc cap.
  rewrite (@twice h k D n H P inc cap),(@thrice h k D n H P inc cap).
  destruct (@budgets h k D pos live deep) as [bill ht].
  destruct (@PhaseDeep.upper h k D pos live deep) as [three_ok two_ok].
  split;split.
  - intro ok. rewrite <-bill,<-ht. now apply PhaseSerial.three_lower.
  - intros [len le]. exact (PhaseSerial.three_grow len le three_ok).
  - intro ok. rewrite <-bill,<-ht. now apply PhaseSerial.two_lower.
  - intros [len le]. exact (PhaseSerial.two_grow len le two_ok).
Qed.

Theorem single h D n H (P:VLevel->Prop) : 0<h -> width h 1<D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (two h 1 P n H <-> amount h 1+2<=n /\ S (S D)<=H).
Proof.
  intros pos deep inc cap. split.
  - exact (proj1 (proj2 (@bounds h 1 D n H P pos ltac:(lia) deep inc cap))).
  - intros [len le]. rewrite (@twice h 1 D n H P inc cap).
    exact (PhaseSerial.two_grow len le (@PairOne.upper h D pos deep)).
Qed.

Print Assumptions twice.
Print Assumptions thrice.
Print Assumptions separate.
Print Assumptions budgets.
Print Assumptions bounds.
Print Assumptions single.
