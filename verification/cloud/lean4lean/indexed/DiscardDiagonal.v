(** Restricted Scott diagonal. The classifier receives the literal
    Scott code of the erased closed function, and is asked whether
    applying that function to that very code terminates. We require
    correctness only for calls whose entire raw and checked profiles
    are fixed, including behavior at every insufficient fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows Scope WeakHead ArrowReader ArrowMachine
  ArrowControl TreeCheck TreeCheckCall CallReader LabelledProgram
  TreeCheckProgram Discard DiscardInfer DiscardCheck DiscardControl.
From Joint Require Reopen Reduction Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition shield x := guard (target (target base)) x.
Definition load (p:tm unit) := label (fun _ => base) p.
Definition quote t := Scott.code (forget t).
Definition self_call t := app t (load (quote t)).
Definition sealed p := shield (load p).
Definition challenge p := quote (sealed p).

Lemma load_scope p : Arrows.scoped 0 p -> Arrows.scoped 0 (load p).
Proof. intro h. unfold load. now apply scoped_label. Qed.
Lemma sealed_scope p : Arrows.scoped 0 p -> Arrows.scoped 0 (sealed p).
Proof. intro h. apply guard_scope, load_scope, h. Qed.
Lemma code_scope t : Arrows.scoped 0 (load (quote t)).
Proof. apply load_scope, Scott.code_closed. Qed.

Section Machine.
Context (env:environment) (ps:list name) (g:Syntax.context).

Definition fixed_profile t :=
  (forall n, defeq n env ps g (emit bottom t) (iden base) = timed 3 n true) /\
  (forall n, infer n env ps g (emit bottom t) = refused n) /\
  (forall n e, check_defeq n env ps g (emit bottom t) e = refused n).

Theorem applied_delay x y n : Arrows.scoped 0 x -> Arrows.scoped 0 y ->
  whnf (S n) env ps g (emit bottom (app (shield x) y)) =
  whnf n env ps g (emit bottom (app x y)).
Proof.
  intros u v. rewrite !core_law by (split; first [apply guard_scope;assumption|assumption]).
  exact (@project env ps g false base (target (target base))
    (emit bottom loop) (emit bottom x) [emit bottom y] n).
Qed.

Lemma applied_infer x y n :
  infer n env ps g (emit bottom (app (shield x) y)) = refused n.
Proof.
  destruct n as [|n]; [reflexivity|].
  change (infer_step (checker n env ps) n env ps true g
    (EApp (guarded (target (target base)) x) (emit bottom y)) = refused (S n)).
  cbn [infer_step].
  change (infer_step (checker n env ps) n env ps true g (guarded (target (target base)) x))
    with (infer (S n) env ps g (guarded (target (target base)) x)).
  rewrite guard_infer. unfold refused. destruct (5 <=? S n); reflexivity.
Qed.

Lemma applied_predicts x y :
  predicts env ps g (emit bottom (app (shield x) y)) (target base).
Proof.
  split; [right;reflexivity|intro n].
  change (infer_step (checker (S n) env ps) (S n) env ps false g
    (EApp (emit bottom (shield x)) (emit bottom y)) = Accept (T (target base))).
  cbn [infer_step].
  change (infer_step (checker (S n) env ps) (S n) env ps false g (emit bottom (shield x)))
    with (infer_type_method (checker (S (S n)) env ps) g (emit bottom (shield x))).
  unfold shield,guard. rewrite (proj2 (unchecked_wrap env ps g false base (target (target base)) loop x)).
  reflexivity.
Qed.

Theorem applied_profile x y : Arrows.scoped 0 x -> Arrows.scoped 0 y ->
  fixed_profile (app (shield x) y).
Proof.
  intros u v. split; [|split].
  - assert (s : Arrows.scoped 0 (app (shield x) y)) by
      (split; [now apply guard_scope|assumption]).
    assert (rd:reads ps 0 bottom B) by (intro;reflexivity).
    assert (h : predicts env ps g (iden base) (target base))
      by (split; [left|intro];apply unchecked_id).
    exact (slow (read_supported (emit_read rd s) env) (id_supported env base)
      (fun _ _ => eq_refl) eq_refl (applied_predicts x y) h).
  - apply applied_infer.
  - intros n e. unfold check_defeq. rewrite applied_infer.
    unfold refused. destruct (5 <=? n); reflexivity.
Qed.

Definition succeeds t := exists n z, whnf n env ps g (emit bottom t) = Accept z.

Lemma load_exact p : Arrows.scoped 0 p -> (succeeds (load p) <-> wh_halts p).
Proof.
  intro h. assert (rd:reads ps 0 bottom B) by (intro;reflexivity).
  unfold succeeds. rewrite (@halting env ps g 0 bottom B _ ltac:(intros i lt; lia)
    (load_scope h) rd).
  unfold forget,load. now rewrite roundtrip.
Qed.

Theorem diagonal_law p : Arrows.scoped 0 p ->
    (succeeds (self_call (sealed p)) <-> Scott.diagonal challenge p).
Proof.
  intro h. assert (sc : Arrows.scoped 0 (app p (challenge p))) by
    (split; [assumption|apply Scott.code_closed]).
  unfold Scott.diagonal. rewrite <- (load_exact sc).
  unfold succeeds. split.
  - intros [[|n] [z ok]]; [discriminate|].
    pose proof (applied_delay n (load_scope h) (code_scope (sealed p))) as eq.
    exists n,z. exact (eq_trans (eq_sym eq) ok).
  - intros [n [z ok]]. exists (S n),z.
    pose proof (applied_delay n (load_scope h) (code_scope (sealed p))) as eq.
    exact (eq_trans eq ok).
Qed.

(** A yes answer chooses divergence, a no answer chooses identity.
    This is weaker than requiring the classifier to return a boolean. *)
Definition reverses (d:tm unit) :=
  forall t, Arrows.scoped 0 t -> fixed_profile (self_call t) ->
    let probe := load (Scott.test d (quote t) Reduction.omega Reduction.identity) in
    (succeeds (self_call t) -> ~ succeeds probe) /\
    (~ succeeds (self_call t) -> succeeds probe).

Theorem no_classifier d : Arrows.scoped 0 d -> ~ reverses d.
Proof.
  intros hd h. apply (@Scott.no_reverse challenge d hd).
  intros p hp.
  assert (prof : fixed_profile (self_call (sealed p))) by
    exact (applied_profile (load_scope hp) (code_scope (sealed p))).
  specialize (h _ (sealed_scope hp) prof). cbn zeta in h.
  assert (sc : Arrows.scoped 0
    (Scott.test d (quote (sealed p)) Reduction.omega Reduction.identity)).
  { split; [split; [split; [exact hd|apply Scott.code_closed]|cbn;lia]|cbn;lia]. }
  rewrite (diagonal_law hp),(load_exact sc) in h. exact h.
Qed.
End Machine.

Theorem applied_invalid {E U G} (wf:VEnvWF E)
    (inj:DefEqInjectivity E) (valid:VCtxWF E U G) x y :
  ~ VExprWF E U G (labelled B (app (shield x) y)).
Proof.
  intro ok. destruct (VExprWF_app_inv wf valid ok) as [d [r [bad _]]].
  apply (@guard_invalid E U G wf inj valid (target (target base)) x).
  now exists (VForallE d r).
Qed.

Print Assumptions shield.
Print Assumptions load.
Print Assumptions quote.
Print Assumptions self_call.
Print Assumptions sealed.
Print Assumptions challenge.
Print Assumptions load_scope.
Print Assumptions sealed_scope.
Print Assumptions code_scope.
Print Assumptions fixed_profile.
Print Assumptions applied_delay.
Print Assumptions applied_infer.
Print Assumptions applied_predicts.
Print Assumptions applied_profile.
Print Assumptions succeeds.
Print Assumptions load_exact.
Print Assumptions diagonal_law.
Print Assumptions reverses.
Print Assumptions no_classifier.
Print Assumptions applied_invalid.
