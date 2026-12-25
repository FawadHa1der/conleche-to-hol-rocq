(** Public minima, quantified over the whole admitted table class.
    Policy comparison requires a path that exposes a local payload.
    The count bounds in Envelope also apply to stopped paths. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable ArrowMachine.
From Joint Require ComposePublic ComposeOpt ComposeMax ComposeImage ComposeSwitch.
From Front Require Import HeadScan HeadDecide.
From Count Require Limits.
From Peel Require Strip Family Hidden.
From Slots Require Import Envelope.
From Slots Require Peak Policy Extrema.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition separates env w :=
  exists f rs ds g x,check_declarations f [] rs=Accept env /\
    decide (Strip.erase env) w=Some (ds,[]) /\ program g x /\ core_supported env x=true /\
    ComposeSwitch.switches env g (wrap w x).

Theorem forty f rs env w ds g x : check_declarations f [] rs=Accept env ->
  decide (Strip.erase env) w=Some (ds,[]) -> program g x -> cost env w<=40 ->
  forall ps fuel,whnf_method (checker_mode NormalReduction fuel env ps) g (wrap w x)=
                 whnf_method (checker_mode EagerReduction fuel env ps) g (wrap w x).
Proof.
  intros ok hit pg room. apply (@Policy.agree _ _ _ _ _ hit pg).
  exact (Nat.le_lt_trans _ _ _ (@combined _ _ _ _ _ _ ok hit 40 room) ComposeOpt.forty).
Qed.

Theorem forty_one n : (exists env w,cost env w<=n /\ separates env w) <-> 41<=n.
Proof.
  split.
  - intros (env & w & room & f & rs & ds & g & x & ok & hit & pg & supp & diff).
    apply Nat.nlt_ge. intro lt.
    pose proof (@combined _ _ _ _ _ _ ok hit 40 ltac:(lia)) as bound.
    pose proof (@Policy.minimum _ _ _ _ _ hit pg supp diff).
    pose proof ComposeOpt.forty. lia.
  - intro room. destruct ComposeMax.switch as (gs & v & ok & vis & _ & _ & size & low & high).
    pose (b:=leaf 0). destruct (@Policy.witness gs v ok vis low high b) as [[batch _] diff].
    destruct (@Policy.graph_path _ _ ok vis) as (ds & _ & run).
    exists (Hidden.rows (D b) gs),(map index v). split;[now rewrite bill,size|].
    exists (ComposePublic.charge b gs v),(Hidden.inputs (D b) gs),ds,empty_context,(body (ident b)).
    split;[assumption|]. split;[apply run|]. split;[apply ComposeSwitch.local_identity|].
    split;[exact (ComposeImage.supported (Hidden.rows (D b) gs) [] (ident b))|now rewrite Policy.external].
Qed.

Theorem thirty c : (exists env x,operands env<=c /\ separates env [x]) <-> 30<=c.
Proof.
  split.
  - intros (env & y & room & f & rs & ds & g & x & ok & hit & pg & supp & diff).
    pose proof (@bound _ _ _ _ _ _ ok hit) as cap. cbn [length] in cap. rewrite Nat.mul_1_l in cap.
    apply (@Extrema.normal_limit c). exact (Nat.le_trans _ _ _
      (@Policy.minimum _ _ _ _ _ hit pg supp diff) (Nat.le_trans _ _ _ cap (Peak.mono room))).
  - intro room. apply Extrema.thirty in room as (gs & j & ds & d & fee & site & test).
    destruct site as (_ & [batch _] & all). pose (b:=leaf 0).
    destruct (all b) as [run _]. exists (Hidden.rows (D b) gs),(index j).
    split;[now rewrite charge|].
    exists 2,(Hidden.inputs (D b) gs),ds,empty_context,(body (ident b)).
    split;[assumption|]. split;[exact run|]. split;[apply ComposeSwitch.local_identity|].
    split;[exact (ComposeImage.supported (Hidden.rows (D b) gs) [] (ident b))|exact (test b)].
Qed.

Theorem thirty_seven c :
  (exists f rs env x ds r,check_declarations f [] rs=Accept env /\ operands env<=c /\
    decide (Strip.erase env) [x]=Some (ds,r) /\ eager_whnf_rounds<=length ds)
  <-> 37<=c.
Proof.
  split.
  - intros (f & rs & env & x & ds & r & ok & room & hit & low).
    pose proof (@bound _ _ _ _ _ _ ok hit) as cap. cbn [length] in cap. rewrite Nat.mul_1_l in cap.
    apply (@Extrema.eager_limit c). exact (Nat.le_trans _ _ _ low
      (Nat.le_trans _ _ _ cap (Peak.mono room))).
  - intro room. apply Extrema.thirty_seven in room as (gs & j & ds & d & fee & site & low).
    destruct site as (len & [batch _] & all). pose (b:=leaf 0).
    destruct (all b) as [run _].
    exists 2,(Hidden.inputs (D b) gs),(Hidden.rows (D b) gs),(index j),ds,[].
    split;[assumption|]. split;[now rewrite charge|]. split;[exact run|now rewrite len].
Qed.

Print Assumptions forty.
Print Assumptions forty_one.
Print Assumptions thirty.
Print Assumptions thirty_seven.
