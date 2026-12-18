(** Deterministic weak head reduction with a bound on beta contractions.
    No typing or normalization premise is needed for the evaluator or
    for its partial correctness. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint headStep (x : VExpr) : option VExpr :=
  match x with
  | VApp f a =>
    match headStep f with
    | Some f' => Some (VApp f' a)
    | None =>
      match f with
      | VLam _ b => Some (vinst0 b a)
      | _ => None
      end
    end
  | _ => None
  end.

Fixpoint headRun (n : nat) (x : VExpr) : option VExpr :=
  match n with
  | 0 => None
  | S m =>
    match headStep x with
    | Some x' => headRun m x'
    | None => Some x
    end
  end.

Lemma headStep_sound {U G x y} :
  headStep x = Some y -> VWHRed venv_empty U vpat_empty G x y.
Proof.
  revert y. induction x as [i|u|c us|f ih a jh|A ih b jh|A ih B jh];
    intros y h; cbn [headStep] in h; try discriminate.
  destruct (headStep f) as [g|] eqn:e.
  - injection h as h. subst. apply VWHR_app. now apply ih.
  - destruct f; try discriminate. injection h as h. subst. apply VWHR_beta.
Qed.

Lemma headStep_complete {U G x y} :
  VWHRed venv_empty U vpat_empty G x y -> headStep x = Some y.
Proof.
  intro h. induction h.
  - cbn [headStep]. now rewrite IHh.
  - exfalso. eapply VIsMajorPremise_vpat_empty; eassumption.
  - reflexivity.
  - contradiction.
Qed.

Lemma headStep_done {U G x} :
  headStep x = None <-> VWHNF venv_empty U vpat_empty G x.
Proof.
  split.
  - intros h y k. rewrite (headStep_complete k) in h. discriminate.
  - intro h. destruct (headStep x) as [y|] eqn:e; [|reflexivity].
    exfalso. exact (h _ (headStep_sound e)).
Qed.

Theorem headRun_mono {n m x h} :
  headRun n x = Some h -> n <= m -> headRun m x = Some h.
Proof.
  revert m x. induction n as [|n ih]; intros [|m] x e le; try discriminate; try lia.
  cbn [headRun] in *. destruct (headStep x); [apply ih; [exact e|lia]|exact e].
Qed.

Theorem headRun_sound {U G n x y} :
  headRun n x = Some y ->
  VWHRedS venv_empty U vpat_empty G x y /\ VWHNF venv_empty U vpat_empty G y.
Proof.
  revert x. induction n as [|n ih]; intros x h; [discriminate|].
  cbn [headRun] in h. destruct (headStep x) as [z|] eqn:e.
  - destruct (ih _ h) as [s t]. split; [eapply VRTC_head; [|exact s]|exact t].
    now apply headStep_sound.
  - injection h as h. subst. split; [exact VRTC_rfl|]. now apply headStep_done.
Qed.

Theorem headRun_complete {U G x y} :
  VWHRedS venv_empty U vpat_empty G x y -> VWHNF venv_empty U vpat_empty G y ->
  exists k, forall n, k <= n -> headRun n x = Some y.
Proof.
  intro h. apply VRTC_to_hd in h. induction h as [x|x y z step tail ih]; intro wh.
  - exists 1. intros [|n] le; [lia|]. cbn [headRun].
    now rewrite (proj2 headStep_done wh).
  - destruct (ih wh) as [k hk]. exists (S k). intros [|n] le; [lia|].
    cbn [headRun]. rewrite (headStep_complete step). apply hk. lia.
Qed.

Print Assumptions headRun_mono.
Print Assumptions headRun_sound.
Print Assumptions headRun_complete.
