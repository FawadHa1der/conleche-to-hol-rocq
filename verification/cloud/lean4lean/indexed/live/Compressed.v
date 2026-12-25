(** Jump past a potentially exponential prefix using only binary
    summaries. Convert to unary only below the caller's round limit. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Import Bare CostTable.
From Bridge Require Alarm Chronology.
From Live Require Import Resume.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition bounded m d :=
  if N.ltb d (N.of_nat m) then N.to_nat d else m.

Lemma saturate m d : bounded m (N.of_nat d)=Nat.min d m.
Proof.
  unfold bounded. destruct (N.ltb_spec (N.of_nat d) (N.of_nat m));
    rewrite ?Nat2N.id;lia.
Qed.

Section Compute.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation go := (jump mode env ps g).

Lemma cap p m f d r x a :
  go p m f (bounded m (N.of_nat d)) r x
     (option_map (bounded m) (option_map N.of_nat a))=go p m f d r x a.
Proof.
  rewrite saturate. unfold jump. destruct a as [i|].
  - cbn [option_map]. rewrite saturate. unfold alarm_response.
    destruct (le_dec i m);[now rewrite Nat.min_l|].
    rewrite Nat.min_r by lia. rewrite (proj2 (Nat.ltb_ge m m)),(proj2 (Nat.ltb_ge i m)) by lia. reflexivity.
  - destruct (le_dec d m);[now rewrite Nat.min_l|].
    rewrite Nat.min_r by lia. replace (m-d) with 0 by lia. rewrite Nat.sub_diag.
    now destruct (paid p m f),(paid p d f).
Qed.

Definition skip p m f w x :=
  let '(ds,ms):=Alarm.install x env in
  let '(d,r):=plan ds w in
  go p m f (bounded m d) r x (option_map (bounded m) (Alarm.detect ds ms w)).

Theorem rounds w x p m f : Chronology.ordered env ->
  skip p m f w x=run_whnf_rounds m (step mode env ps g f) (start p (wrap w x)).
Proof.
  intro ord. destruct (@realize env w ord) as (ds & r & hit & cost).
  pose proof (@Alarm.exact env x w ds r ord hit) as seen.
  unfold Alarm.alarm in seen. rewrite Alarm.costs in seen.
  unfold skip. rewrite Alarm.costs,cost,seen,cap.
  apply HeadDecision.finite_iff in hit as [route fin].
  symmetry. now apply resume.
Qed.

Theorem method w x f : Chronology.ordered env ->
  skip false (whnf_round_limit mode) f w x=
    whnf_method (checker_mode mode (S f) env ps) g (wrap w x).
Proof. intro ord. now rewrite rounds. Qed.
End Compute.

Definition evaluate fuel env ps g w x :=
  match fuel with
  | 0=>Decline OutOfFuel
  | S f=>if core_supported env x then skip NormalReduction env ps g false normal_whnf_rounds f w x
         else Decline UnsupportedExpression
  end.

Theorem public fuel env ps g w x : Chronology.ordered env ->
  evaluate fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof.
  intros ord. destruct fuel as [|f];[reflexivity|].
  unfold evaluate,whnf,checker. rewrite HeadExact.supported. now rewrite rounds.
Qed.
Corollary admitted k rs env fuel ps g w x : check_declarations k [] rs=Accept env ->
  evaluate fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof. intro ok. apply public. exact (@Chronology.chronological k rs env ok). Qed.

Print Assumptions saturate.
Print Assumptions cap.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions admitted.
