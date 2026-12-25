(** Compute costs on the analysis table and dispatch in the original.
    Only convert indices strictly below the supplied round budget.
    Nothing is assumed about the payload or the remaining expression. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Chronology Bare.
From Peel Require Import Charge.
From Peel Require Strip Lookup Path Signals Pending Prefix.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

From Peel Require Jump.
From Joint Require Import ArrowMachine.
From Zeta Require Factor Reflect.
From Relay Require Rewrite Operational.

Section Eval.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (limit:Rewrite.budget).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Local Abbreviation plan := (Rewrite.table limit env).
Local Abbreviation dispatch := (Jump.dispatch mode env ps g).

Lemma agrees ds m f y a :
  dispatch m f (N.of_nat (length ds)) (prior plan ds) (final_depth plan ds) y
    (option_map (fun i=>(N.of_nat i,high plan (firstn i ds))) a)=
  Factor.jump mode env ps g plan ds m f y a.
Proof.
  destruct a as [i|].
  - unfold Jump.dispatch,Factor.jump,Prefix.interrupt. cbn [option_map]. now rewrite Jump.affordable.
  - destruct ds as [|k ds];[reflexivity|].
    unfold Jump.dispatch,Factor.jump. cbn [option_map]. rewrite Jump.affordable,Nat2N.id.
    change (N.eqb (N.of_nat (length (k::ds))) 0) with false.
    destruct (Nat.ltb_spec (length (k::ds)) m).
    + reflexivity.
    + replace (m-length (k::ds)) with 0 by lia. now destruct ((1<=?f) && _).
Qed.

Definition skip m f w x :=
  let '(costs,alarms):=Signals.install (Strip.depth plan) x (Strip.erase plan) in
  let '(d,r,_,p,h):=Path.plan costs w in
  dispatch m f d p h (wrap r x) (Signals.detect costs alarms w).

Theorem rounds m f w x : Chronology.ordered (Strip.erase plan) ->
  skip m f w x=run m f (wrap w x).
Proof.
  intro ord. destruct (@Path.realize plan w ord) as (ds&r&hit&price).
  pose proof (@Signals.exact plan x w ds r ord hit) as got.
  unfold Signals.alarm in got. rewrite Signals.costs in got. unfold Path.table in price.
  unfold skip. rewrite Signals.costs,price,got,agrees.
  apply HeadDecision.finite_iff in hit as [path _].
  symmetry. exact (@Operational.raw limit mode env ps g w ds r path m f x).
Qed.

Theorem method f w x : Chronology.ordered env ->
  skip (whnf_round_limit mode) f w x=
    whnf_method (checker_mode mode (S f) env ps) g (wrap w x).
Proof. intro ord. exact (@rounds _ f w x (Lookup.chronological (@Rewrite.chronological limit env ord))). Qed.
End Eval.

Definition evaluate limit fuel env ps g w x :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S f=>if core_supported env x
      then skip NormalReduction env ps g limit normal_whnf_rounds f w x
      else Decline UnsupportedExpression
  end.

Theorem public limit fuel env ps g w x : Chronology.ordered (Rewrite.guide limit env) ->
  evaluate limit fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof.
  intro ord. destruct fuel as [|f];[reflexivity|].
  unfold evaluate,whnf,checker. rewrite HeadExact.supported. now rewrite rounds.
Qed.

Corollary admitted limit k rs env fuel ps g w x : check_declarations k [] rs=Accept env ->
  evaluate limit fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof. intro ok. apply public. exact (Lookup.chronological (@Rewrite.admitted limit k rs env ok)). Qed.

Theorem released k env w ds mode ps g x m f : path (Rewrite.guide k env) w ds [] ->
  program g x ->
  run_whnf_rounds m (step mode env ps g f) (wrap w x)=
  run_whnf_rounds m (step mode (Rewrite.table k env) ps g f) (wrap w x).
Proof.
  intros route pg.
  rewrite (@Operational.raw k mode env ps g w ds [] route m f x),
    (@Pending.raw mode (Rewrite.table k env) ps g w ds [] route m f x).
  apply Reflect.transfer. exact pg.
Qed.

Theorem exposed k env w ds mode ps g x fuel :
  decide (Rewrite.guide k env) w=Some (ds,[]) -> program g x ->
  whnf_method (checker_mode mode fuel env ps) g (wrap w x)=
  whnf_method (checker_mode mode fuel (Rewrite.table k env) ps) g (wrap w x).
Proof.
  intros hit pg. destruct fuel as [|f];[reflexivity|].
  apply HeadDecision.finite_iff in hit as [route _].
  exact (@released k env w ds mode ps g x (whnf_round_limit mode) f route pg).
Qed.

Print Assumptions agrees.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions admitted.
Print Assumptions released.
Print Assumptions exposed.
