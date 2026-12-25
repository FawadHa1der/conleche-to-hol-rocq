(** At width two a single graph realizes both separate minima
    simultaneously, including the four typed trace certificates. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf ComposeData.
From Joint Require ComposePublic.
From Count Require Limits.
From Live Require Uniform Boundaries.
From Peel Require Family Hidden.
From Slots Require Import Implement.
From Forty Require Import Slice.
From Forty Require Witness.
From Zeta Require Import Enumerate JointTest.
From Zeta Require Rows FourRows Ternary Trade Small.
From BinaryCost Require Probe.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem first gs a : valid gs -> wide 2 gs -> In a (scores gs) ->
  N.of_nat a=99999%N -> 35<=bill gs a.
Proof.
  intros ok cap hit eq.
  destruct (@FourRows.project gs a 2 ok cap) as (ys & good & size & same & width).
  rewrite <-size. apply (@Probe.reject 35 34 ys a);[now rewrite eq;apply Probe.gap|assumption|assumption|].
  rewrite same. apply filter_In. split;[assumption|apply Nat.leb_refl].
Qed.

Theorem bands gs a b : valid gs -> wide 2 gs ->
  N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  incl [b;Nat.pred b;a;Nat.pred a] (scores gs) -> 45<=expense gs.
Proof.
  intros ok rows small big all.
  assert (ha:In a (scores gs)) by (apply all;cbn [In];auto).
  assert (hb:In b (scores gs)) by (apply all;now left).
  assert (pa:In (Nat.pred a) (scores gs)) by (apply all;cbn [In];auto).
  assert (pb:In (Nat.pred b) (scores gs)) by (apply all;cbn [In];auto).
  pose proof (@first gs (Nat.pred a) ok rows pa ltac:(lia)).
  pose proof (@Slice.strict gs (Nat.pred a) a ltac:(lia) ltac:(lia) ha).
  pose proof (@Ternary.gap 2 gs a (Nat.pred b) (Nat.le_refl _) rows ltac:(lia) ltac:(lia) pb).
  pose proof (@Slice.strict gs (Nat.pred b) b ltac:(lia) ltac:(lia) hb).
  pose proof (Slice.total gs b). lia.
Qed.

Theorem lower n c : capped 2 n c targets -> 26<=S n /\ 45<=c.
Proof.
  intros (gs & ok & cost & [size width] & sites). split.
  - refine (Nat.le_trans _ _ _ _ size). apply Family.binary. exists gs.
    split;[reflexivity|]. split.
    + intro b. split;[apply Hidden.hidden|]. rewrite Hidden.recover. apply Uniform.width. now split.
    + split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|exact sites].
  - apply (@scores_iff _ _ ok) in sites.
    exact (Nat.le_trans _ _ _ (@bands _ _ _ ok width Limits.normal_cost Limits.eager_cost sites) cost).
Qed.

Definition prefix : graph := rev
  [[];[0;0];[1;1];[2;2];[3;3];[4;4];[5];[6;6];[7;7];[8;8];[9;9];
   [10];[11];[12;12];[13;11];[14;14];[15;15];[16;16];[17;17];[18;18]].
Definition tree : graph := [[24];[23;21];[22;22];[21;21];[19;19];[19]]++prefix.

Lemma shape : expense tree=45 /\ length tree=26 /\ valid tree /\ wide 2 tree.
Proof. vm_compute. repeat constructor. Qed.

Theorem actual : instances tree targets.
Proof.
  destruct shape as (_ & len & ok & _).
  intros d [<-|[<-|[<-|[<-|[]]]]].
  - exists 25. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.eager_cost. vm_compute. reflexivity.
  - exists 24. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.eager_cost. vm_compute. reflexivity.
  - exists 20. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.normal_cost. vm_compute. reflexivity.
  - exists 19. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.normal_cost. vm_compute. reflexivity.
Qed.

Theorem joint n c : capped 2 n c targets <-> 26<=S n /\ 45<=c.
Proof.
  split;[apply lower|]. intros [rows cost].
  destruct shape as (paid & size & good & width). exists tree.
  split;[assumption|]. split;[lia|]. split;[split;[lia|assumption]|exact actual].
Qed.

Theorem frontier limit n c :
  (Trade.source limit 2 n c targets <-> 26<=S n /\ 45<=c) /\
  (Trade.typed_let 2 n c targets <-> 26<=S n /\ 45<=c).
Proof.
  rewrite (@Trade.public limit 2 n c targets Boundaries.positive),<-typed_run,Trade.translate.
  split;apply joint.
Qed.

Print Assumptions first.
Print Assumptions bands.
Print Assumptions lower.
Print Assumptions shape.
Print Assumptions actual.
Print Assumptions joint.
Print Assumptions frontier.
