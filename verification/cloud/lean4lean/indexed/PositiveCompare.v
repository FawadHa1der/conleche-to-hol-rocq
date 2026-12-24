(** A sufficient operational test for the public comparison. Descend
    under common binders. At a nontrivial application comparison, test
    the actual preconditions of the cheap-head route and stop at its
    first alpha test. No recursive fallback to public conversion. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker EagerPolicy.
From Joint Require Import BodyCalc.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition app_head e := match e with EApp _ _ => true | _ => false end.

Definition cheap rec k g t s :=
  (app_head t || app_head s) && negb (core_is_true s) &&
  match core_proof_irrel rec k g t s with
  | Accept None =>
    match whnf_core_method rec true g t, whnf_core_method rec true g s with
    | Accept a, Accept b => core_alpha_eq a b
    | _, _ => false
    end
  | _ => false
  end.

Lemma skip rec k g t s : core_alpha_eq t s = false -> (app_head t || app_head s) = true ->
  core_quick rec k g t s = Accept None.
Proof.
  intros a h. unfold core_quick. rewrite a. apply orb_true_iff in h as [x|y].
  - destruct t;try discriminate. reflexivity.
  - destruct s;try discriminate. destruct t;reflexivity.
Qed.

Lemma cheap_ok rec k ds ps g t s :
  cheap (inference_only rec) k g t s = true ->
  defeq_step rec k ds ps g t s = Accept true.
Proof.
  unfold cheap. rewrite !andb_true_iff. intros [[app no] h].
  apply negb_true_iff in no. unfold defeq_step. destruct (core_alpha_eq t s) eqn:a.
  { unfold core_quick. now rewrite a. }
  rewrite (skip _ _ _ a app). unfold core_true_shortcut. rewrite no. cbn [andb Syntax.bind].
  destruct (core_proof_irrel _ _ _ _ _) as [[]| |];try discriminate.
  destruct (whnf_core_method _ _ _ t);try discriminate.
  destruct (whnf_core_method _ _ _ s);try discriminate.
  cbn [Syntax.bind core_lazy_delta]. unfold core_quick. now rewrite h.
Qed.

Fixpoint route mode k ds ps g t s :=
  match k with
  | 0 => false
  | S j =>
    if core_alpha_eq t s then true else
    match t,s with
    | EPi _ _ a b, EPi _ _ c d | ELam _ _ a b, ELam _ _ c d =>
        route mode j ds ps g a c &&
        route mode j ds ps (push_binding g a None) b d
    | _,_ => cheap (inference_only (checker_mode mode j ds ps)) j g t s
    end
  end.

Theorem route_ok mode k ds ps : forall g t s,
  route mode k ds ps g t s = true ->
  defeq_method (checker_mode mode k ds ps) g t s = Accept true.
Proof.
  induction k as [|k ih];[discriminate|]. intros g t s.
  change (route mode (S k) ds ps g t s = true -> defeq_step (checker_mode mode k ds ps) k ds ps g t s = Accept true).
  cbn [route]. destruct (core_alpha_eq t s) eqn:a.
  { unfold defeq_step,core_quick. now rewrite a. }
  intros h. destruct t,s;try exact (cheap_ok _ _ h);
    apply andb_true_iff in h as [p q]; unfold defeq_step,core_quick;
    rewrite a;cbn [inference_only defeq_method];rewrite (ih _ _ _ p);
    cbn [Syntax.bind]; now rewrite (ih _ _ _ q).
Qed.

Definition argument k ds ps g x :=
  route (if is_eager_reduce_argument x then EagerReduction else NormalReduction) k ds ps g.

Lemma application_ok k ds ps g x A B : argument k ds ps g x A B = true ->
  application_type_defeq (checker k ds ps) g x A B = Accept true.
Proof.
  unfold argument, application_type_defeq.
  destruct (is_eager_reduce_argument x);destruct k;apply route_ok.
Qed.

Print Assumptions skip.
Print Assumptions cheap_ok.
Print Assumptions route_ok.
Print Assumptions application_ok.
