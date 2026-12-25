(** A total decision procedure for the forwarding phase, even on
    cyclic or partial tables. Infinite expansion is distinguished
    from a finite computation which exceeds the public round cap. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadExact HeadPath HeadPump HeadDecide HeadResult.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem exact env w ans : decide env w=ans <-> correct env w ans.
Proof.
  split;[intros <-;apply sound|]. intro right.
  exact (@deterministic env w _ _ (sound env w) right).
Qed.
Theorem finite_iff env w ds r :
  decide env w=Some (ds,r) <-> path env w ds r /\ final env r.
Proof. apply exact. Qed.
Theorem infinite_iff env w : decide env w=None <->
  forall k,exists ds,scan env k w=Some (ds,Spent).
Proof. apply exact. Qed.
Theorem no_finish env w : decide env w=None <->
  ~exists ds r,path env w ds r /\ final env r.
Proof.
  split.
  - intros no (ds & r & done). apply finite_iff in done. congruence.
  - intro never. destruct (decide env w) as [[ds r]|] eqn:hit;[|reflexivity].
    exfalso. apply never. exists ds,r. now apply finite_iff.
Qed.

Lemma carry env w ds r : path env w ds r ->
  forall other,(forall n,In n ds -> read other n=read env n) -> path other w ds r.
Proof.
  induction 1 as [w|n t u ds r get sub ih];intros other same;[constructor|].
  eapply move;[now rewrite (same n (or_introl eq_refl)),get|].
  apply ih. intros x hit. apply same. now right.
Qed.

(** Preserve only the instructions actually inspected. Even the
    annotations and names in the remaining graph may change. *)
Theorem local env w ds r : decide env w=Some (ds,r) ->
  forall other,(forall n,In n (ds++firstn 1 r) -> read other n=read env n) ->
  decide other w=Some (ds,r).
Proof.
  rewrite finite_iff. intros [route done] other same. apply finite_iff. split.
  - refine (@carry env w ds r route other _).
    intros n m. apply same,in_or_app. now left.
  - destruct r as [|n t];[exact I|].
    cbn [final] in *. rewrite (same n);[exact done|]. apply in_or_app. right. now left.
Qed.

Theorem bounded env w ds r : decide env w=Some (ds,r) ->
  forall k,scan env k w=
    if length ds<?k then option_map (fun z=>(ds,z)) (stop env r)
    else Some (firstn k ds,Spent).
Proof. rewrite exact. apply finite. Qed.

Theorem methods env w mode ps g f x : safe x ->
  2<=f ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=
  match decide env w with
  | None=>Decline OutOfFuel
  | Some (ds,r)=>run_whnf_rounds (whnf_round_limit mode-length ds)
      (step mode env ps g f) (start (ready false ds) (wrap r x))
  end.
Proof.
  intros guard deep. pose proof (sound env w) as valid.
  destruct (decide env w) as [[ds r]|].
  - exact (@HeadResult.method mode env ps g f x guard w ds r (proj1 valid) deep).
  - exact (@diverges_method mode env ps g f x guard w valid).
Qed.

Theorem outcome env w fuel ps g x : safe x -> core_supported env x=true ->
  match decide env w with
  | None=>whnf fuel env ps g (wrap w x)=Decline OutOfFuel
  | Some (ds,r)=>match stop env r with
    | Some z=>whnf fuel env ps g (wrap w x)=
      if (length ds<?normal_whnf_rounds) && (price ds<=?fuel)
      then answer x z else Decline OutOfFuel
    | None=>normal_whnf_rounds<=length ds ->
      whnf fuel env ps g (wrap w x)=Decline OutOfFuel
    end
  end.
Proof.
  intros guard ok. pose proof (sound env w) as valid.
  destruct (decide env w) as [[ds r]|].
  - destruct (stop env r) as [z|] eqn:get.
    + exact (@HeadResult.public env w ds r z (proj1 valid) get fuel ps g x guard ok).
    + intro long. exact (@timeout env w ds r (proj1 valid) long fuel ps g x guard ok).
  - exact (@diverges env w valid fuel ps g x guard ok).
Qed.

Print Assumptions exact.
Print Assumptions finite_iff.
Print Assumptions infinite_iff.
Print Assumptions no_finish.
Print Assumptions carry.
Print Assumptions local.
Print Assumptions bounded.
Print Assumptions methods.
Print Assumptions outcome.
