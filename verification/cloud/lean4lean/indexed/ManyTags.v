(** Two outside coordinates play different roles. The hidden one
    must be absent from all three masks. Only the marker edit
    touches a marker, and the two low edits disagree on the signal.
    Reuse the earlier exterior repair for the lower price. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel SupportWeight WinnerFocus WindowCount.
From Joint Require MarkerCount MarkerWorld MarkerRepair WindowWorld WinnerErase
  OutsideHigh FilterBudget FilterCount PeakCount PeakPack PeakEdit
  SignalRoute TripleRow.
From Joint Require Import ManyWorld.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma present d x i : i<d ->
  (In i (positions (code d x)) <-> 0<nth i x 0).
Proof.
  intro lt. split;[apply FilterBudget.row|]. intro pos.
  destruct (in_dec Nat.eq_dec i (positions (code d x))) as [mem|absent];[assumption|].
  pose proof (@OutsideHigh.omitted d x i lt absent). lia.
Qed.

Lemma label k j l x i : j<k -> l<k -> i<width 1 k ->
  nth (1+j) x 0=0 -> 0<nth (1+l) x 0 -> 0<nth i x 0 ->
  In (true,(code (width 1 k) x,i)) (FilterBudget.short 1 k j).
Proof.
  intros jl ll small off lit win. apply filter_In. split.
  - apply PeakCount.member. split;[apply code_length|]. split.
    + exact ((proj2 (@FilterBudget.used 1 k _ i l (code_length (width 1 k) x)
        (proj2 (@present (width 1 k) x (1+l) ltac:(unfold width;lia)) lit))) ll).
    + now apply present.
  - unfold FilterBudget.keep. cbn [fst snd andb]. rewrite negb_true_iff.
    apply Bool.not_true_is_false. rewrite FilterCount.here. intro mem.
    apply FilterBudget.row in mem. lia.
Qed.

Lemma mark_in k j l : j<k -> l<k -> j<>l ->
  In (mark k l) (FilterBudget.short 1 k j).
Proof.
  intros jl ll ne. unfold mark. apply (@label k j l);try assumption;[unfold width;lia| | |].
  all: rewrite SignalRoute.side by lia.
  all: repeat match goal with |- context [ ?a =? ?b ] => destruct (Nat.eqb_spec a b) end;lia.
Qed.

Lemma low_in k j l q : j<k -> l<k -> j<>l ->
  In (low k l q) (FilterBudget.short 1 k j).
Proof.
  intros jl ll ne. unfold low,TripleRow.token,TripleRow.mask.
  apply (@label k j l);try assumption;[unfold width;lia| | |].
  all: rewrite SignalRoute.side by lia.
  all: repeat match goal with |- context [ ?a =? ?b ] => destruct (Nat.eqb_spec a b) end;lia.
Qed.

Lemma mark_seen k l x : l<k -> PeakPack.seen 1 k (mark k l) x ->
  0<nth 0 x 0 /\ 0<nth (1+l) x 0.
Proof.
  intros ll seen. unfold mark in seen. apply PeakPack.region in seen as [_ [mask _]].
  split;apply (@FilterBudget.row (width 1 k));rewrite mask;apply present;[unfold width;lia| |unfold width;lia|].
  all: rewrite SignalRoute.side by lia.
  all: repeat match goal with |- context [ ?a =? ?b ] => destruct (Nat.eqb_spec a b) end;lia.
Qed.

Lemma low_seen k l q x : l<k -> PeakPack.seen 1 k (low k l q) x ->
  0<nth (1+l) x 0 /\ (if q then 0<nth (1+k) x 0 else nth (1+k) x 0=0).
Proof.
  intros ll seen. unfold low,TripleRow.token in seen. apply PeakPack.region in seen as [_ [mask _]].
  split.
  - apply (@FilterBudget.row (width 1 k)). rewrite mask,TripleRow.members by assumption.
    destruct q;cbn [In];auto.
  - destruct q.
    + apply (@FilterBudget.row (width 1 k)). rewrite mask,TripleRow.members by assumption. now left.
    + apply (@OutsideHigh.omitted (width 1 k));[unfold width;lia|].
      rewrite mask,TripleRow.members by assumption. cbn [In]. intuition lia.
Qed.

Lemma probe k j l q : j<k -> l<k -> j<>l ->
  exists x,nth 0 x 0=0 /\ nth (1+j) x 0=0 /\ (q=false -> nth (1+k) x 0=0) /\
    leap (PeakEdit.change 1 k (low k l q)) (MarkerWorld.out 1 k) (S (width 1 k)) x.
Proof.
  intros jl ll ne.
  assert (labels:In (TripleRow.token 1 k l q (1+l)) (MarkerCount.tickets 1 k)).
  { apply TripleRow.listed;[lia|assumption|]. rewrite TripleRow.members by assumption.
    destruct q;cbn [In];auto. }
  unfold TripleRow.token in labels. apply MarkerCount.listed in labels.
  destruct (@MarkerRepair.repair_outer 1 k _ _ labels) as [x [lo hi]].
  assert (mask:code (width 1 k) x=TripleRow.mask 1 k l q).
  { apply (proj1 (proj1 (@WinnerErase.changed_iff (width 1 k) (TripleRow.mask 1 k l q) (1+l) x)
      ltac:(intro eq;apply (@MarkerWorld.misses 1 k x);split;[|assumption];
        unfold MarkerWorld.outer,WindowWorld.change,WindowWorld.wrap in lo;
        unfold MarkerWorld.base,WindowWorld.base,WindowWorld.wrap;cbn [vlevel_eval] in lo |- *;now rewrite eq in lo))). }
  assert (zero:forall i,i<width 1 k -> i<>1+l -> (q=true -> i<>1+k) -> nth i x 0=0).
  { intros i lt other spare. apply (@OutsideHigh.omitted (width 1 k));[assumption|].
    rewrite mask,TripleRow.members by assumption. destruct q;cbn [In];intuition lia. }
  assert (off:nth 0 x 0=0) by (apply zero;unfold width;lia).
  exists x. split;[assumption|]. split;[apply zero;unfold width;lia|].
  split;[intro e;apply zero;unfold width;try lia;congruence|]. split;[|exact hi].
  unfold low,TripleRow.token,PeakEdit.change,PeakEdit.wire.
  unfold MarkerWorld.outer,WindowWorld.change,WindowWorld.wrap,WindowWorld.floor in lo.
  cbn [vlevel_eval gate] in lo |- *. rewrite off in lo |- *. cbn [vlevel_imax_nat] in lo |- *. lia.
Qed.

Print Assumptions present.
Print Assumptions label.
Print Assumptions mark_in.
Print Assumptions low_in.
Print Assumptions mark_seen.
Print Assumptions low_seen.
Print Assumptions probe.
