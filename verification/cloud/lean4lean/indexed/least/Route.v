(** Transfer a complete local fuel curve through a graph of identity
    wrappers. The final row spends the wrapper charge on its payload,
    while earlier rows may need a higher floor to reconstruct a call.
    No payload admission hypothesis is used here. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows BottomView SeedTower ComposeData ComposeTable ArrowMachine.
From Joint Require PolicyCore BottomRawInfer.
From Front Require Import HeadScan HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Peel Require Charge Expose Mask.
From Slots Require Policy.
From Relay Require Graph GraphRun Plan.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition offset k d := match d with 0=>0 | S _=>k+2 end.
Definition price k d p := Nat.max (GraphRun.fee k d) (offset k d+p).

Lemma local env ps g x fuel env' ps' :
  program g x -> core_supported env' x=true ->
  core fuel env ps g x=whnf fuel env' ps' g x.
Proof.
  intros pg ok. rewrite public_core by assumption.
  exact (@PolicyCore.stable NormalReduction env ps env' ps' g fuel x pg).
Qed.

Lemma floor k d f :
  GraphRun.fee k d <= S f ->
  match d with 0=>True | 1=>1<=f | _=>1<=f /\ S k+2<=f end.
Proof. destruct d as [|[|d]];cbn [GraphRun.fee];lia. Qed.

Lemma charged k a gs w ds g ps x f m env qs :
  path (GraphRun.guide k a gs) w ds [] ->
  program g x -> core_supported env x=true ->
  Expose.answer (GraphRun.plan k a gs) ps g x ds m f=
  if (GraphRun.fee k (length ds)<=?S f) && (length ds<?m)
  then whnf (S f-offset k (length ds)) env qs g x
  else Decline OutOfFuel.
Proof.
  intros route pg ok.
  pose proof (@GraphRun.charges k a gs w ds [] route) as pay.
  unfold Expose.answer. destruct ds as [|n [|j ds]].
  - destruct (0<?m) eqn:lt;cbn [length GraphRun.fee offset];rewrite lt;[|reflexivity].
    now apply local.
  - destruct (@Mask.tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h.
    destruct (length [n]<?m) eqn:lt;[|now rewrite andb_false_r].
    rewrite andb_true_r. cbn [andb length GraphRun.fee offset].
    destruct (Nat.leb_spec (k+3) (S f)) as [fits|miss].
    + rewrite (proj2 (Nat.leb_le 1 f) ltac:(lia)),andb_true_l.
      replace (S f-(k+2)) with (f-S k) by lia. apply local;assumption.
    + replace (f-S k) with 0 by lia. now destruct (1<=?f).
  - destruct (@Mask.tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h.
    destruct (length (n::j::ds)<?m) eqn:lt;[|now rewrite andb_false_r].
    rewrite andb_true_r. cbn [andb length GraphRun.fee offset].
    destruct (Nat.leb_spec (k+4) (S f)) as [fits|miss].
    + rewrite (proj2 (Nat.leb_le 1 f) ltac:(lia)),
        (proj2 (Nat.leb_le (S k+2) f) ltac:(lia)).
      replace (S f-(k+2)) with (f-S k) by lia. apply local;assumption.
    + rewrite (proj2 (Nat.leb_gt (S k+2) f) ltac:(lia)),andb_false_r. reflexivity.
Qed.

Theorem method k a gs w g ps t mode fuel env qs :
  valid gs -> below (length gs) w -> program g (body t) ->
  let d := pay (scores gs) w in
  whnf_method (checker_mode mode fuel (Graph.rows k a gs) ps) g (calls w (body t))=
  if (GraphRun.fee k d<=?fuel) && (d<?whnf_round_limit mode)
  then whnf (fuel-offset k d) env qs g (body t)
  else Decline OutOfFuel.
Proof.
  intros good vis pg d. destruct (@GraphRun.path k gs w good vis) as (ds & len & all).
  unfold d. rewrite <-Policy.external,<-len.
  rewrite (@Plan.exposed _ _ _ ds mode ps g _ fuel (all a) pg).
  destruct fuel as [|f].
  - destruct ds as [|n [|j ds]];[reflexivity| |];
      cbn [length GraphRun.fee];match goal with |- context[?x<=?0]=>destruct (Nat.leb_spec x 0);[lia|reflexivity] end.
  - pose proof (proj1 (@HeadDecision.finite_iff _ _ _ _) (all a)) as [route _].
    fold (GraphRun.plan k a gs). rewrite (@Expose.method mode _ ps g _ _ ds f pg route).
    exact (@charged k a gs _ ds g ps _ f _ env qs route pg (BottomRawInfer.support _ _)).
Qed.

Theorem public k a gs w g ps t fuel env qs :
  valid gs -> below (length gs) w -> program g (body t) ->
  let d := pay (scores gs) w in
  whnf fuel (Graph.rows k a gs) ps g (calls w (body t))=
  if (GraphRun.fee k d<=?fuel) && (d<?normal_whnf_rounds)
  then whnf (fuel-offset k d) env qs g (body t)
  else Decline OutOfFuel.
Proof.
  intros good vis pg d. rewrite <-Policy.external.
  unfold whnf at 1. destruct fuel as [|f].
  - destruct d as [|[|j]];[reflexivity| |];
      cbn [GraphRun.fee];match goal with |- context[?x<=?0]=>destruct (Nat.leb_spec x 0);[lia|reflexivity] end.
  - rewrite HeadExact.supported,BottomRawInfer.support,Policy.external.
    exact (@method k a gs w g ps t NormalReduction (S f) env qs good vis pg).
Qed.

Print Assumptions local.
Print Assumptions floor.
Print Assumptions charged.
Print Assumptions method.
Print Assumptions public.

(** A program needing two or more units of local fuel absorbs the
    extra reconstruction floor even along an arbitrarily long route. *)
Lemma simplification k d p : 0<p ->
  price k d p =
    match d with 0=>p | 1=>k+2+p | _=>k+2+Nat.max 2 p end.
Proof. destruct d as [|[|d]];unfold price;cbn [GraphRun.fee offset];lia. Qed.

Lemma positive k d p : 0<price k d p.
Proof. destruct d as [|[|d]];unfold price;cbn [GraphRun.fee];lia. Qed.

Lemma fits k d p fuel : 0<p ->
  (price k d p<=?fuel)=((GraphRun.fee k d<=?fuel) && (p<=?fuel-offset k d)).
Proof.
  intro pos. apply Bool.eq_true_iff_eq. unfold price.
  rewrite andb_true_iff,!Nat.leb_le,Nat.max_lub_iff. lia.
Qed.

Theorem transfer k a gs w g ps t mode fuel env qs p y :
  valid gs -> below (length gs) w -> program g (body t) -> 0<p ->
  (forall f,whnf f env qs g (body t)=
    if p<=?f then Accept y else Decline OutOfFuel) ->
  let d:=pay (scores gs) w in
  whnf_method (checker_mode mode fuel (Graph.rows k a gs) ps) g (calls w (body t))=
    if (price k d p<=?fuel) && (d<?whnf_round_limit mode)
    then Accept y else Decline OutOfFuel.
Proof.
  intros good vis pg pos curve d. rewrite (@method k a gs w g ps t mode fuel env qs good vis pg).
  fold d. rewrite curve,fits by assumption.
  now destruct (GraphRun.fee k d<=?fuel),(d<?whnf_round_limit mode),(p<=?fuel-offset k d).
Qed.

Theorem shift k a gs w g ps t fuel env qs p y :
  valid gs -> below (length gs) w -> program g (body t) -> 0<p ->
  (forall f,whnf f env qs g (body t)=
    if p<=?f then Accept y else Decline OutOfFuel) ->
  let d:=pay (scores gs) w in
  whnf fuel (Graph.rows k a gs) ps g (calls w (body t))=
    if (price k d p<=?fuel) && (d<?normal_whnf_rounds)
    then Accept y else Decline OutOfFuel.
Proof.
  intros good vis pg pos curve d. rewrite (@public k a gs w g ps t fuel env qs good vis pg).
  fold d. rewrite curve,fits by assumption.
  now destruct (GraphRun.fee k d<=?fuel),(d<?normal_whnf_rounds),(p<=?fuel-offset k d).
Qed.

Print Assumptions simplification.
Print Assumptions positive.
Print Assumptions fits.
Print Assumptions transfer.
Print Assumptions shift.
