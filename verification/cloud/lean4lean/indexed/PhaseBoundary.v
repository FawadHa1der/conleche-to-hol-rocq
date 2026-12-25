(** At the first deep depth, a free outside line has value at most
    U+2. Swap its singleton for the marker price in the expensive
    case. This removes the last one-marker exception at that depth. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel SparseGate HiddenModel HiddenCount WindowCount
  SignalRoute JointDeepBounds FilterHit PairTwoLists.
From Joint Require GuardLimit MarkerCount MarkerSplit PeakMachine PeakStatic DepthRows
  DepthGather DepthRay PairTwo Phases PhaseCut PhaseSerial PhaseExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation price := PairTwo.price.
Local Abbreviation b h k := (S (width h k)).
Local Abbreviation q h k := (S (S (b h k))).
Local Abbreviation amount := MarkerSplit.charge.

Definition choose h k (f:nat->nat) :=
  match DepthGather.first k (q h k) f with
  | Some j=>if f j<=?b h k then origin else PhaseCut.cut h k (q h k) f j
  | None=>PairTwo.choose h k (q h k) f
  end.

Lemma size h k f : 0<h -> 0<k -> fits h k (q h k) (choose h k f).
Proof.
  intros pos live. unfold choose,PairTwo.choose.
  destruct (DepthGather.first k (q h k) f) as [j|] eqn:pick.
  - apply find_some in pick as [mem _]. apply in_seq in mem.
    destruct (f j<=?b h k);[apply origin_fit|apply PhaseCut.fit];lia.
  - destruct (f k<?q h k);[destruct (f k<=?b h k)|];
      [apply origin_fit|apply marked_fit|apply bare_fit];lia.
Qed.

Lemma read h k f u : 0<h -> vlevel_wf (width h k) u -> depth u<=b h k ->
  (forall j,j<=k -> f j=val (line h k j (q h k)) u) ->
  (result (choose h k f) u=true <-> PeakMachine.total h k u).
Proof.
  intros pos wf dep seen. unfold choose.
  destruct (DepthGather.first k (q h k) f) as [j|] eqn:pick.
  - assert (known:DepthRows.known h k (q h k) u f) by (intros i lt;apply seen;lia).
    destruct (@DepthGather.picked h k (q h k) u f j known pick) as [lt [free eq]].
    destruct (Nat.leb_spec (f j) (b h k)) as [cheap|expensive].
    + rewrite origin_read. symmetry. apply (@PairTwoLists.cheap h k (q h k) u j wf ltac:(lia) ltac:(lia)).
      now rewrite <-seen by lia.
    + apply (@PhaseCut.read h k (q h k) f j u pos lt ltac:(unfold width;lia) wf known free).
      rewrite side_base in eq by assumption. apply find_some in pick as [_ hit].
      apply Nat.ltb_lt in hit. lia.
  - apply PairTwo.decode;try assumption;try lia.
    replace (q h k) with (DepthRay.height h k (b h k)) by (unfold DepthRay.height;lia).
    now apply DepthRay.ceiling.
Qed.

Theorem upper h k : 0<h -> 0<k ->
  Phases.two h k (b h k) (amount h k+2) (q h k).
Proof.
  intros pos live. exists (PairTwo.first h k (q h k)),
    (fun rs=>fst (choose h k (price rs))),(fun rs=>snd (choose h k (price rs))).
  split.
  - apply Forall_forall. intros x mem. apply in_map_iff in mem as [j [<- _]].
    apply line_ok;lia.
  - split.
    + intro rs. unfold PairTwo.first. rewrite length_map,length_seq. now apply size.
    + intros u wf dep. exact (@read h k _ u pos wf dep (@PairTwo.prices h k (q h k) u)).
Qed.

Theorem rectangle h k n H (P:VLevel->Prop) : 0<h -> 0<k ->
  (forall u,depth u=b h k -> P u) -> (forall u,P u -> depth u<=b h k) ->
  (PhaseExact.two h k P n H <-> amount h k+2<=n /\ q h k<=H).
Proof.
  intros pos live inc cap. split.
  - exact (proj1 (proj2 (@PhaseExact.bounds h k (b h k) n H P pos live ltac:(lia) inc cap))).
  - intros [le ht]. rewrite (@PhaseExact.twice h k (b h k) n H P inc cap).
    exact (PhaseSerial.two_grow le ht (@upper h k pos live)).
Qed.

Print Assumptions size.
Print Assumptions read.
Print Assumptions upper.
Print Assumptions rectangle.
