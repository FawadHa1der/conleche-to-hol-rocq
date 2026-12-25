(** Complete three-round spectrum. Two rounds cost at most one more
    query at the very same height. The only possible exception to
    equality is a deep instance with one marker and at least two
    outside coordinates, at the exact adaptive count. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount.
From Joint Require RangeTotal SignalCap AtlasExact PhaseExact Phases PhaseSerial
  PhaseInside PhaseShallow PhaseWide.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation price := RangeTotal.cost.
Local Abbreviation cap := SignalCap.cap.

Definition residual h k D := h=1 /\ 2<=k /\ width h k<D.

Section Promise.
Variables (h k D:nat) (P:VLevel->Prop).
Hypotheses (inc:forall u,depth u=D -> P u) (limit:forall u,P u -> depth u<=D).

Lemma sufficient n H : price h k D<=n -> cap h k D<=H ->
  (~residual h k D -> PhaseExact.two h k P n H) /\
  (price h k D<n -> PhaseExact.two h k P n H) /\ PhaseExact.three h k P n H.
Proof.
  intros len ht.
  assert (embed:PhaseExact.two h k P n H -> PhaseExact.three h k P n H).
  { rewrite (@PhaseExact.twice h k D n H P inc limit),(@PhaseExact.thrice h k D n H P inc limit).
    apply Phases.embed. }
  assert (enough:PhaseExact.two h k P n H ->
    (~residual h k D -> PhaseExact.two h k P n H) /\
    (price h k D<n -> PhaseExact.two h k P n H) /\ PhaseExact.three h k P n H) by auto.
  destruct (le_dec D (width h k)) as [small|deep].
  - apply enough. now apply (proj2 (@PhaseShallow.rectangle h k D n H P small inc limit)).
  - destruct (Nat.eq_dec h 0) as [->|pos].
    + apply enough. rewrite (@PhaseExact.twice 0 k D n H P inc limit).
      exact (PhaseSerial.two_grow len ht (PhaseShallow.bare k D)).
    + destruct (Nat.eq_dec k 0) as [->|live].
      * apply enough. exact (@PhaseInside.inside h D n H P ltac:(lia) ltac:(lia) inc limit len ht).
      * destruct (@PhaseExact.budgets h k D ltac:(lia) ltac:(lia) ltac:(lia)) as [bill height].
        rewrite bill in len |- *. rewrite height in ht.
        destruct (@PhaseExact.bounds h k D n H P ltac:(lia) ltac:(lia) ltac:(lia) inc limit)
          as [three [_ two]].
        split.
        -- unfold residual. intro other.
           apply (proj2 (@PhaseWide.rectangle h k D P ltac:(lia) ltac:(lia)
             ltac:(lia) inc limit n H ltac:(lia))). auto.
        -- split;[intro room;apply two;lia|apply three;auto].
Qed.

Theorem three n H :
  PhaseExact.three h k P n H <-> price h k D<=n /\ cap h k D<=H.
Proof.
  split.
  - rewrite (@PhaseExact.thrice h k D n H P inc limit). apply PhaseSerial.three_lower.
  - intros [len ht]. exact (proj2 (proj2 (sufficient len ht))).
Qed.

Theorem two n H : (~residual h k D \/ n<>price h k D) ->
  (PhaseExact.two h k P n H <-> price h k D<=n /\ cap h k D<=H).
Proof.
  intro cases. split.
  - rewrite (@PhaseExact.twice h k D n H P inc limit). apply PhaseSerial.two_lower.
  - intros [len ht]. destruct (sufficient len ht) as [exact_case [spare _]].
    destruct cases;[apply exact_case|apply spare];[assumption|lia].
Qed.

Theorem compression n H :
  (AtlasExact.trees h k P n H <-> PhaseExact.three h k P n H) /\
  (AtlasExact.trees h k P n H -> PhaseExact.two h k P (S n) H).
Proof.
  rewrite (proj2 (@AtlasExact.spectrum h k D n H P inc limit)),three. split;[tauto|].
  intros [len ht]. apply (proj1 (proj2 (@sufficient (S n) H ltac:(lia) ht))). lia.
Qed.

Theorem exception n H :
  AtlasExact.trees h k P n H -> ~PhaseExact.two h k P n H ->
  residual h k D /\ n=price h k D /\ cap h k D<=H.
Proof.
  rewrite (proj2 (@AtlasExact.spectrum h k D n H P inc limit)).
  intros [len ht] no. destruct (sufficient len ht) as [shape [more _]].
  assert (small:~price h k D<n) by (intro large; exact (no (more large))).
  split;[|lia].
  assert (nn:~~residual h k D) by (intro other;exact (no (shape other))).
  unfold residual in *. lia.
Qed.
End Promise.

Print Assumptions sufficient.
Print Assumptions three.
Print Assumptions two.
Print Assumptions compression.
Print Assumptions exception.
