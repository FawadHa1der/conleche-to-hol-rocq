(** Exact two-round spectrum for the marker family. All promises
    between exact and bounded depth have the same joint optimum. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount.
From Joint Require MarkerSplit WindowExactCount WindowExact RangeTotal SignalCap
  MenuCount AtlasBounds AtlasExact PhaseExact PhaseSpectrum PhaseFrontier Phases
  ManyWorld ManyCost ManySpecial ManySep ManyLoss.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation adaptive := RangeTotal.cost.
Local Abbreviation cap := SignalCap.cap.

Theorem lower k D n H : 2<=k -> S (S (width 1 k))<=D ->
  Phases.two 1 k D n H -> amount 1 k+3<=n.
Proof.
  intros many deep.
  apply (@ManyCost.lower k D n H (@ManySpecial.all k)
    (fun j l jl ll ne x _ => @ManySep.one k j l jl ll ne x)
    (fun x => @ManyLoss.joint k x many) many deep).
Qed.

Theorem rectangle k D n H (P:VLevel->Prop) : 2<=k -> S (S (width 1 k))<=D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (PhaseExact.two 1 k P n H <-> amount 1 k+3<=n /\ S (S D)<=H).
Proof.
  intros many deep inc limit.
  destruct (@PhaseExact.bounds 1 k D n H P ltac:(lia) ltac:(lia) ltac:(lia) inc limit)
    as [_ [necessary sufficient]].
  split;[intro ok;split|exact sufficient].
  - rewrite (@PhaseExact.twice 1 k D n H P inc limit) in ok. exact (@lower k D n H many deep ok).
  - exact (proj2 (necessary ok)).
Qed.

Definition extra h k D := (h=?1) && (2<=?k) && (S (S (width h k))<=?D).
Definition cost h k D := if extra h k D then S (adaptive h k D) else adaptive h k D.

Lemma region h k D : extra h k D=true <->
  h=1 /\ 2<=k /\ S (S (width h k))<=D.
Proof. unfold extra. rewrite !andb_true_iff,!Nat.leb_le,Nat.eqb_eq. tauto. Qed.

Theorem two h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (PhaseExact.two h k P n H <-> cost h k D<=n /\ cap h k D<=H).
Proof.
  intros inc limit. unfold cost. destruct (extra h k D) eqn:e.
  - apply region in e as [-> [many deep]].
    destruct (@PhaseExact.budgets 1 k D ltac:(lia) ltac:(lia) ltac:(lia)) as [bill ht].
    rewrite bill,ht,(@rectangle k D n H P many deep inc limit). lia.
  - apply (@PhaseFrontier.spectrum h k D n H P inc limit).
    unfold PhaseFrontier.open_case. intros (one & many & deep & _).
    assert (extra h k D=true) by (apply region;auto). congruence.
Qed.

Theorem spectrum h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (AtlasExact.lists h k P n H <-> AtlasBounds.cost h k D<=n /\ cap h k D<=H) /\
  (PhaseExact.two h k P n H <-> cost h k D<=n /\ cap h k D<=H) /\
  (PhaseExact.three h k P n H <-> adaptive h k D<=n /\ cap h k D<=H) /\
  (AtlasExact.trees h k P n H <-> adaptive h k D<=n /\ cap h k D<=H).
Proof.
  intros inc limit. destruct (@AtlasExact.spectrum h k D n H P inc limit) as [fixed trees].
  split;[exact fixed|]. split;[exact (@two h k D n H P inc limit)|].
  split;[exact (@PhaseSpectrum.three h k D P inc limit n H)|exact trees].
Qed.

Theorem separation h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (AtlasExact.trees h k P n H /\ ~PhaseExact.two h k P n H <->
    PhaseFrontier.open_case h k D n H).
Proof.
  intros inc limit. rewrite (@two h k D n H P inc limit),
    (proj2 (@AtlasExact.spectrum h k D n H P inc limit)).
  unfold cost,PhaseFrontier.open_case. pose proof (region h k D).
  destruct (extra h k D);[assert (true=true) by reflexivity;intuition lia|].
  assert (false<>true) by discriminate. intuition lia.
Qed.

Definition queries k := (k+1)*2^k+1.
Definition saving k := 1+(2^k-2)*(k+5).

Lemma counts k D : 2<=k -> S (S (width 1 k))<=D ->
  adaptive 1 k D=queries k /\ cost 1 k D=S (queries k) /\
  AtlasBounds.cost 1 k D=S (queries k)+saving k /\ cap 1 k D=S (S D).
Proof.
  intros many deep. destruct (@PhaseExact.budgets 1 k D ltac:(lia) ltac:(lia) ltac:(lia)) as [bill ht].
  assert (price:amount 1 k+2=queries k).
  { unfold MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices,queries.
    assert (1<=2^k) by (change (2^0<=2^k);apply Nat.pow_le_mono_r;lia).
    change (2^1) with 2. change (1*2^(1-1)-1) with 0. cbv zeta. nia. }
  assert (on:extra 1 k D=true) by (apply region;auto).
  unfold cost,AtlasBounds.cost. rewrite on,bill,price,ht,
    (proj2 (Nat.leb_gt D (width 1 k)) ltac:(lia)),
    (proj2 (Nat.eqb_neq D (S (width 1 k))) ltac:(lia)),
    (proj2 (Nat.eqb_neq k 0) ltac:(lia)),(proj2 (Nat.eqb_neq k 1) ltac:(lia)).
  change (1=?0) with false. cbn [orb]. unfold MenuCount.price,saving.
  change (2^(1+1)) with 4. repeat split;nia.
Qed.

Example wider : (S (queries 3)+saving 3,S (queries 3),queries 3)=(83,34,33) /\
  (S (queries 4)+saving 4,S (queries 4),queries 4)=(209,82,81).
Proof. now split. Qed.
Print Assumptions lower.
Print Assumptions rectangle.
Print Assumptions region.
Print Assumptions two.
Print Assumptions spectrum.
Print Assumptions separation.
Print Assumptions counts.
Print Assumptions wider.
