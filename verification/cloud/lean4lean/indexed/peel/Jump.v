(** One binary planning pass and a call to the actual checker.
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

Lemma affordable i m :
  N.ltb (N.of_nat i) (N.of_nat m)=(i<?m).
Proof. apply Bool.eq_true_iff_eq. rewrite N.ltb_lt,Nat.ltb_lt. lia. Qed.

Section Eval.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Definition dispatch m f d p h y (alarm:option (N*nat)) :=
  match alarm with
  | Some (i,a)=>if N.ltb i (N.of_nat m) && (1<=?f) && (a<=?f)
                 then Decline UnsupportedExpression else Decline OutOfFuel
  | None=>if N.eqb d 0 then run m f y else
          if N.ltb d (N.of_nat m) && (1<=?f) && (p<=?f)
          then run (m-N.to_nat d) f (Pending.defer h y)
          else Decline OutOfFuel
  end.

Lemma agrees ds m f y a :
  dispatch m f (N.of_nat (length ds)) (prior env ds) (final_depth env ds) y
    (option_map (fun i=>(N.of_nat i,high env (firstn i ds))) a)=
  Pending.jump mode env ps g ds m f y a.
Proof.
  destruct a as [i|].
  - unfold dispatch,Pending.jump,Prefix.interrupt. cbn [option_map]. now rewrite affordable.
  - destruct ds as [|k ds];[reflexivity|].
    unfold dispatch,Pending.jump. cbn [option_map]. rewrite affordable,Nat2N.id.
    change (N.eqb (N.of_nat (length (k::ds))) 0) with false.
    destruct (Nat.ltb_spec (length (k::ds)) m).
    + reflexivity.
    + replace (m-length (k::ds)) with 0 by lia. now destruct ((1<=?f) && _).
Qed.

Definition skip m f w x :=
  let '(costs,alarms):=Signals.install (Strip.depth env) x (Strip.erase env) in
  let '(d,r,_,p,h):=Path.plan costs w in
  dispatch m f d p h (wrap r x) (Signals.detect costs alarms w).

Theorem rounds m f w x : Chronology.ordered (Strip.erase env) ->
  skip m f w x=run m f (wrap w x).
Proof.
  intro ord. destruct (@Path.realize env w ord) as (ds&r&hit&price).
  pose proof (@Signals.exact env x w ds r ord hit) as got.
  unfold Signals.alarm in got. rewrite Signals.costs in got. unfold Path.table in price.
  unfold skip. rewrite Signals.costs,price,got,agrees.
  apply HeadDecision.finite_iff in hit as [path _].
  symmetry. exact (@Pending.raw mode env ps g w ds r path m f x).
Qed.

Theorem method f w x : Chronology.ordered env ->
  skip (whnf_round_limit mode) f w x=
    whnf_method (checker_mode mode (S f) env ps) g (wrap w x).
Proof. intro ord. exact (@rounds _ f w x (Lookup.chronological ord)). Qed.
End Eval.

Definition evaluate fuel env ps g w x :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S f=>if core_supported env x
      then skip NormalReduction env ps g normal_whnf_rounds f w x
      else Decline UnsupportedExpression
  end.

Theorem public fuel env ps g w x : Chronology.ordered (Strip.erase env) ->
  evaluate fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof.
  intro ord. destruct fuel as [|f];[reflexivity|].
  unfold evaluate,whnf,checker. rewrite HeadExact.supported. now rewrite rounds.
Qed.

Corollary admitted k rs env fuel ps g w x : check_declarations k [] rs=Accept env ->
  evaluate fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof. intro ok. apply public. exact (@Lookup.admitted k rs env ok). Qed.

Print Assumptions affordable.
Print Assumptions agrees.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions admitted.
