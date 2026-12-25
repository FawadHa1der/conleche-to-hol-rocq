(** The adaptive rectangle can be attained with one synchronization
    in the entire positive deep range except possibly h=1, k>=2.
    No fixed list at that query count works, at any height. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount.
From Joint Require PeakStatic PeakMachine MarkerSplit PhaseExact PhaseSerial
  PairTwo AtlasExact.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation amount := MarkerSplit.charge.

Section Deep.
Variables (h k D:nat) (P:VLevel->Prop).
Hypotheses (pos:0<h) (live:0<k) (deep:width h k<D)
  (inc:forall u,depth u=D -> P u) (cap:forall u,P u -> depth u<=D).

Theorem rectangle n H : 2<=h \/ k=1 ->
  (PhaseExact.two h k P n H <-> amount h k+2<=n /\ S (S D)<=H).
Proof.
  intros [many| ->]; [|exact (@PhaseExact.single h D n H P pos deep inc cap)].
  split.
  - exact (proj1 (proj2 (@PhaseExact.bounds h k D n H P pos live deep inc cap))).
  - intros [len le]. rewrite (@PhaseExact.twice h k D n H P inc cap).
    exact (PhaseSerial.two_grow len le (@PairTwo.upper h k D many live deep)).
Qed.

Theorem one_sync n H : 2<=h \/ k=1 ->
  (PhaseExact.two h k P n H <-> AtlasExact.trees h k P n H).
Proof.
  intro shape. rewrite (rectangle n H shape),
    (proj2 (@AtlasExact.spectrum h k D n H P inc cap)).
  destruct (@PhaseExact.budgets h k D pos live deep) as [count ht].
  now rewrite count,ht.
Qed.

Theorem separation : 2<=h \/ k=1 ->
  PhaseExact.two h k P (amount h k+2) (S (S D)) /\
  forall H n,n<=amount h k+2 -> ~AtlasExact.lists h k P n H.
Proof.
  intro shape. split.
  - apply rectangle;auto.
  - intros H n le (xs & f & len & _ & ok).
    pose proof (@PhaseExact.separate h k D P inc xs f pos live deep ok). lia.
Qed.
End Deep.

Print Assumptions rectangle.
Print Assumptions one_sync.
Print Assumptions separation.
