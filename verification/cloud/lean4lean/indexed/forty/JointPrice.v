(** Four independent singleton queries on a common table. Bills count
    the body references once, regardless of how many queries are run. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData.
From Front Require Import HeadDecide.
From Count Require Limits.
From Live Require Needed Boundaries.
From Peel Require Strip Lookup Family Hidden.
From Slots Require Import Implement Envelope.
From Slots Require Compile.
From Forty Require Hole Distinct Slice Gap Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma first gs x : valid gs -> In x (scores gs) -> N.of_nat x=99999%N ->
  31<=Slice.bill gs x.
Proof.
  intros ok hit eq. destruct (@Slice.cut gs x ok hit) as (ys & good & paid & mem).
  apply Nat.nlt_ge. intro low. apply (@Hole.impossible x eq).
  exact (@Distinct.necessary _ _ 30 good mem ltac:(lia)).
Qed.

Lemma bands gs a b : valid gs -> N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  incl [b;Nat.pred b;a;Nat.pred a] (scores gs) -> 40<=expense gs.
Proof.
  intros ok small big all.
  assert (ha:In a (scores gs)) by (apply all;cbn [In];auto).
  assert (hb:In b (scores gs)) by (apply all;now left).
  assert (pa:In (Nat.pred a) (scores gs)) by (apply all;cbn [In];auto).
  assert (pb:In (Nat.pred b) (scores gs)) by (apply all;cbn [In];auto).
  pose proof (@first gs (Nat.pred a) ok pa ltac:(lia)).
  pose proof (@Slice.strict gs (Nat.pred a) a ltac:(lia) ltac:(lia) ha).
  pose proof (@Gap.gap gs a (Nat.pred b) ltac:(lia) ltac:(lia) pb).
  pose proof (@Slice.strict gs (Nat.pred b) b ltac:(lia) ltac:(lia) hb).
  pose proof (Slice.total gs b). lia.
Qed.

Theorem lower gs : valid gs -> (forall d,Boundaries.targets d -> In d (scores gs)) ->
  40<=expense gs.
Proof.
  intro good. exact (@bands gs _ _ good Limits.normal_cost Limits.eager_cost).
Qed.

Definition shared c :=
  exists f rs env,check_declarations f [] rs=Accept env /\ operands env<=c /\
    forall d,Boundaries.targets d -> exists n ds r,
      decide (Strip.erase env) [n]=Some (ds,r) /\ length ds=d.

Theorem necessary c : shared c -> 40<=c.
Proof.
  intros (f & rs & env & ok & budget & queries).
  destruct (Compile.compile (Strip.erase env)) as (gs & good & _ & expense' & all).
  refine (Nat.le_trans _ _ _ (@lower gs good _) (Nat.le_trans _ _ _ expense' budget)).
  intros d want. destruct (queries d want) as (x & ds & r & path & length').
  specialize (all x).
  rewrite (@Needed.spelled _ _ _ _ (@Lookup.admitted _ _ _ ok) path),length' in all.
  destruct all as [zero|mem];[pose proof (@Boundaries.positive d want);lia|exact mem].
Qed.

Definition certified c :=
  exists gs,expense gs<=c /\ length gs=19 /\
    forall d,Boundaries.targets d -> exists j ds,Family.instance gs j ds d.

Lemma forget c : certified c -> shared c.
Proof.
  intros (gs & budget & _ & queries).
  assert (target:Boundaries.targets eager_whnf_rounds) by now left.
  destruct (queries _ target) as (j & ds & _ & [batch _] & _).
  exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
  split;[exact batch|]. split;[now rewrite charge|].
  intros d want. destruct (queries d want) as (i & path & len & _ & run).
  exists (index i),path,[]. split;[exact (proj1 (run (leaf 0)))|assumption].
Qed.

Theorem typed c : certified c <-> 40<=c.
Proof.
  split;[intro cert;exact (@necessary _ (forget cert))|].
  intro room. destruct Witness.joint as (gs & eq & len & run).
  exists gs. split;[lia|auto].
Qed.

Theorem exact c : shared c <-> 40<=c.
Proof. split;[apply necessary|intro room;apply forget;now apply typed]. Qed.

Print Assumptions first.
Print Assumptions bands.
Print Assumptions lower.
Print Assumptions necessary.
Print Assumptions forget.
Print Assumptions typed.
Print Assumptions exact.
