(** Comparison below products or lambdas exposed by cheap head
    reduction and by any later lazy unfolding. The remaining number
    of lazy rounds bounds only transitions. Each binder callback
    starts with the original predecessor checker depth. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker EagerPolicy.
From Joint Require Import LazyCompare LazyInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Binders.
Variable smaller : context -> expr -> expr -> bool.
Variable rec : methods.
Hypothesis ok : forall g t s, smaller g t s = true -> defeq_method rec g t s = Accept true.
Variable k : nat.
Variables (ds:environment) (ps:list name) (g:context).

Definition binds t s :=
  match t,s with
  | EPi _ _ a b, EPi _ _ c d | ELam _ _ a b, ELam _ _ c d =>
      smaller g a c && smaller (push_binding g a None) b d
  | _,_ => false
  end.

Lemma immediate t s : binds t s = true -> core_quick rec k g t s = Accept (Some true).
Proof.
  unfold core_quick. destruct (core_alpha_eq t s);[reflexivity|].
  destruct t,s;try discriminate;intros h;
    apply andb_true_iff in h as [fstok sndok];rewrite (ok fstok);
    cbn [Syntax.bind];now rewrite (ok sndok).
Qed.

Fixpoint loop r t s :=
  match r with
  | 0 => false
  | S j =>
    if core_alpha_eq t s then true else
    binds t s ||
    ((candidate t || candidate s) && other rec k ds g t s &&
     match advance rec ds ps g t s with
     | Some (a,b) => loop j a b
     | None => false
     end)
  end.

Theorem loop_ok r : forall t s, loop r t s = true ->
  core_lazy_delta r rec k ds ps g t s = Accept (ConversionDone true).
Proof.
  induction r as [|r ih];[discriminate|]. intros t s.
  cbn [loop]. destruct (core_alpha_eq t s) eqn:alpha.
  - cbn [core_lazy_delta]. unfold core_quick. now rewrite alpha.
  - rewrite orb_true_iff,!andb_true_iff. intros [hit|[[head pre] step]].
    + cbn [core_lazy_delta]. now rewrite (immediate hit).
    + destruct (advance rec ds ps g t s) as [[a b]|] eqn:hit;[|discriminate].
      rewrite (next r alpha head pre hit). exact (ih a b step).
Qed.

Theorem loop_more r : forall t s, follow rec k ds ps g r t s = true -> loop r t s = true.
Proof.
  induction r as [|r ih];[discriminate|]. intros t s.
  cbn [follow loop]. destruct (core_alpha_eq t s);[reflexivity|].
  intro hit. apply orb_true_iff. right.
  destruct ((candidate t || candidate s) && other rec k ds g t s);[|discriminate].
  destruct (advance rec ds ps g t s) as [[a b]|];[now apply ih|discriminate].
Qed.

Definition begin t s :=
  (candidate t || candidate s) && negb (core_is_true s) &&
  match core_proof_irrel rec k g t s with
  | Accept None =>
    match whnf_core_method rec true g t, whnf_core_method rec true g s with
    | Accept a, Accept b => loop (S k) a b
    | _,_ => false
    end
  | _ => false
  end.

Lemma begin_more t s : via rec k ds ps g t s = true -> begin t s = true.
Proof.
  unfold via,begin. rewrite !andb_true_iff. intros [a h]. split;[exact a|].
  destruct (core_proof_irrel _ _ _ _ _) as [[]| |];try discriminate.
  destruct (whnf_core_method _ _ _ t);try discriminate.
  destruct (whnf_core_method _ _ _ s);try discriminate.
  now apply loop_more.
Qed.
End Binders.

Lemma begin_ok smaller rec k ds ps g t s :
  (forall h a b, smaller h a b = true -> defeq_method rec h a b = Accept true) ->
  begin smaller (inference_only rec) k ds ps g t s = true ->
  defeq_step rec k ds ps g t s = Accept true.
Proof.
  intros ok. unfold begin. rewrite !andb_true_iff. intros [[app no] h].
  apply negb_true_iff in no. unfold defeq_step. destruct (core_alpha_eq t s) eqn:a.
  { unfold core_quick. now rewrite a. }
  rewrite (bypass _ _ _ a app). unfold core_true_shortcut. rewrite no.
  cbn [andb Syntax.bind].
  destruct (core_proof_irrel _ _ _ _ _) as [[]| |];try discriminate.
  destruct (whnf_core_method _ _ _ t);try discriminate.
  destruct (whnf_core_method _ _ _ s);try discriminate.
  cbn [Syntax.bind]. rewrite (@loop_ok smaller (inference_only rec) ok _ _ _ _ _ _ _ h).
  reflexivity.
Qed.

Fixpoint route mode k ds ps g t s :=
  match k with
  | 0 => false
  | S j =>
     let smaller := route mode j ds ps in
     if core_alpha_eq t s then true else
       binds smaller g t s ||
       begin smaller (inference_only (checker_mode mode j ds ps)) j ds ps g t s
  end.

Theorem route_ok : reliable route.
Proof.
  intros mode k ds ps. induction k as [|k ih];[discriminate|]. intros g t s.
  change (route mode (S k) ds ps g t s = true -> defeq_step (checker_mode mode k ds ps) k ds ps g t s = Accept true).
  cbn [route]. destruct (core_alpha_eq t s) eqn:a.
  { unfold defeq_step,core_quick. now rewrite a. }
  rewrite orb_true_iff. intros [b|h].
  - unfold defeq_step. now rewrite (@immediate _ (inference_only (checker_mode mode k ds ps)) ih k g t s b).
  - exact (begin_ok ih h).
Qed.

Theorem extends : includes LazyCompare.route route.
Proof.
  intros mode k ds ps. induction k as [|k ih];[discriminate|]. intros g t s.
  cbn [route LazyCompare.route]. destruct (core_alpha_eq t s);[reflexivity|].
  rewrite orb_true_iff. intros h. destruct t,s;try solve [right;apply begin_more,h].
  all: left;apply andb_true_iff in h as [p q];apply andb_true_iff;split;now apply ih.
Qed.

Print Assumptions immediate.
Print Assumptions loop_ok.
Print Assumptions loop_more.
Print Assumptions begin_more.
Print Assumptions begin_ok.
Print Assumptions route_ok.
Print Assumptions extends.
