(** A projection can erase divergence. Its unchecked proof-irrelevance
    comparison ignores even the selected argument. Fixing the first
    argument to omega yields a family with uniform raw and checked
    responses that retains all weak-head behavior of its payload. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows Scope WeakHead ArrowReader ArrowMachine
  ArrowControl TreeCheck TreeCheckCall CallReader LabelledProgram
  TreeCheckProgram Discard DiscardInfer DiscardCheck.
From Joint Require Reopen Reduction Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition wrap i a b x y := app (app (proj i a b) x) y.
Definition loop := label (fun _ : unit => base) Reduction.omega.
Definition guard a x := wrap false base a loop x.
Definition guarded a x := emit bottom (guard a x).

Lemma wrap_scope i a b x y k : Arrows.scoped k x -> Arrows.scoped k y ->
    Arrows.scoped k (wrap i a b x y).
Proof.
  intros u v. cbn [Arrows.scoped wrap proj]. destruct i;
    cbn [pick]; repeat split; try assumption;lia.
Qed.

Lemma loop_scope k : Arrows.scoped k loop.
Proof. cbn; lia. Qed.

Lemma guard_scope a x k : Arrows.scoped k x -> Arrows.scoped k (guard a x).
Proof. intro u. apply wrap_scope; [apply loop_scope|assumption]. Qed.

Lemma guard_read ps a x k : Arrows.scoped k x ->
    read ps k (guarded a x) = Some (labelled B (guard a x)).
Proof. intro u. apply emit_read; [intro;reflexivity|now apply guard_scope]. Qed.

Section Machine.
Context (env:environment) (ps:list name) (g:Syntax.context).

Lemma core_law t n : Arrows.scoped 0 t ->
    whnf n env ps g (emit bottom t) = core n env ps g (emit bottom t).
Proof.
  intro u. apply public_core.
  - exists 0,bottom,t. split; [intros j h;lia|auto].
  - assert (rd:reads ps 0 bottom B) by (intro;reflexivity).
    exact (read_supported (emit_read rd u) env).
Qed.

Theorem project_law i a b x y n : Arrows.scoped 0 x -> Arrows.scoped 0 y ->
  whnf (S n) env ps g (emit bottom (wrap i a b x y)) =
  whnf n env ps g (emit bottom (pick i x y)).
Proof.
  intros u v. rewrite core_law by (now apply wrap_scope).
  rewrite core_law by (destruct i;assumption).
  refine (eq_trans (@project env ps g i a b (emit bottom x) (emit bottom y) [] n) _).
  destruct i; reflexivity.
Qed.

Theorem erasure a x n : Arrows.scoped 0 x ->
  whnf (S n) env ps g (guarded a x) = whnf n env ps g (emit bottom x).
Proof. intro u. exact (project_law false base a n (loop_scope 0) u). Qed.

Theorem diverges n : whnf n env ps g (emit bottom loop) = Decline OutOfFuel.
Proof.
  rewrite core_law by apply loop_scope. induction n; [reflexivity|].
  change (core (S n) env ps g (core_apps
    (ELam NameAnon BDefault (T base) (EApp (EBVar 0) (EBVar 0)))
    [ELam NameAnon BDefault (T base) (EApp (EBVar 0) (EBVar 0))]) = Decline OutOfFuel).
  rewrite apply_batch. exact IHn.
Qed.

Lemma unchecked_wrap i a b x y :
  predicts env ps g (emit bottom (wrap i a b x y)) (pick i a b).
Proof.
  split; [right;destruct i;reflexivity|intro n].
  change (infer_step (checker (S n) env ps) (S n) env ps false g
    (EApp (EApp (emit bottom (proj i a b)) (emit bottom x)) (emit bottom y)) = Accept (T (pick i a b))).
  cbn [infer_step]. rewrite proj_step, join. cbn [bind].
  change (whnf_method (checker (S n) env ps) g (EPi NameAnon BDefault (T a) (T (arr b (pick i a b)))))
    with (Accept (EPi NameAnon BDefault (T a) (T (arr b (pick i a b))))).
  cbn [bind]. unfold instantiate. rewrite fixed,join.
  change (Accept (subst 0 (emit bottom y) (T (pick i a b))) = Accept (T (pick i a b))).
  now rewrite fixed.
Qed.

Theorem raw_wrap i a b x y c n : Arrows.scoped 0 x -> Arrows.scoped 0 y ->
  defeq n env ps g (emit bottom (wrap i a b x y)) (iden c) =
    timed (proof_cost (pick i a b) (target c)) n (match_type (pick i a b) c).
Proof.
  intros u v. apply slow.
  - assert (rd:reads ps 0 bottom B) by (intro;reflexivity).
    exact (read_supported (emit_read rd (wrap_scope i a b u v)) env).
  - apply id_supported.
  - intros;reflexivity.
  - reflexivity.
  - apply unchecked_wrap.
  - split; [left|intro];apply unchecked_id.
Qed.

Theorem raw_guarded a x c n : Arrows.scoped 0 x ->
  defeq n env ps g (guarded (target a) x) (iden c) =
    timed (proof_cost (target a) (target c)) n (same_shape a c).
Proof.
  intro u. unfold guarded, guard.
  rewrite raw_wrap by (first [apply loop_scope|assumption]).
  change (match_type (pick false base (target a)) c) with (same_shape a c && same_shape a c).
  now rewrite andb_diag.
Qed.

Definition refused {X} n : result X :=
  if 5 <=? n then Reject TypeMismatch else Decline OutOfFuel.

Lemma loop_infer n :
  infer n env ps g (emit bottom loop) = refused n.
Proof.
  destruct n as [|[|n]]; [reflexivity|reflexivity|].
  pose proof (clash_right env ps base (S n) (push_binding g (T base) None)) as h.
  unfold timed in h. unfold refused.
  change (5 <=? S (S n)) with (4 <=? S n).
  change (infer (S (S n)) env ps g (emit bottom loop)) with
    (infer_step (checker (S n) env ps) (S n) env ps true g (emit bottom loop)).
  unfold loop,Reduction.omega,Reduction.dup. cbn [label emit infer_step].
  fold (T base). rewrite read_type. cbn [bind]. rewrite sort_head by apply level_ok.
  cbn [bind nth_error bound_context push_binding binding_type]. rewrite closed.
  change (whnf_method (checker (S n) env ps) (push_binding g (T base) None) (T base))
    with (Accept (T base)).
  cbn [bind]. cbv beta iota zeta delta [T base etch bottom].
  change (application_type_defeq (checker (S n) env ps)
    (push_binding g (EPi NameAnon BDefault (ESort LZero) (EBVar 0)) None)
    (EBVar 0) (ESort LZero) (EPi NameAnon BDefault (ESort LZero) (EBVar 0)))
    with (cmp env ps (S n) (push_binding g (T base) None) (ESort LZero) (T base)).
  rewrite h. destruct (4 <=? S n); reflexivity.
Qed.

Theorem guard_infer a x n :
  infer n env ps g (guarded a x) = refused n.
Proof.
  destruct n as [|[|n]]; [reflexivity|reflexivity|].
  change (infer_step (checker (S n) env ps) (S n) env ps true g
    (EApp (EApp (emit bottom (proj false base a)) (emit bottom loop)) (emit bottom x)) =
    refused (S (S n))).
  cbn [infer_step]. rewrite proj_step,join. cbn [bind].
  change (whnf_method (checker (S n) env ps) g
    (EPi NameAnon BDefault (T base) (T (arr a (pick false base a)))))
    with (Accept (EPi NameAnon BDefault (T base) (T (arr a (pick false base a))))).
  change (infer_step (checker (S n) env ps) (S n) env ps true g (emit bottom loop))
    with (infer (S (S n)) env ps g (emit bottom loop)).
  rewrite loop_infer. unfold refused. destruct (5 <=? S (S n)); reflexivity.
Qed.

Theorem guard_check a x e n :
  check_defeq n env ps g (guarded a x) e = refused n.
Proof.
  unfold check_defeq. rewrite guard_infer. unfold refused. destruct (5 <=? n); reflexivity.
Qed.

Theorem contrast x : Arrows.scoped 0 x ->
  let z := guarded (target base) x in
  (forall n, whnf (S n) env ps g z = whnf n env ps g (emit bottom x)) /\
  (forall n, defeq n env ps g z (iden base) = timed 3 n true) /\
  (forall n, infer n env ps g z = refused n) /\
  (forall n e, check_defeq n env ps g z e = refused n).
Proof.
  intros u z. unfold z. repeat split; intros;
    [now apply erasure|rewrite raw_guarded by assumption; reflexivity|apply guard_infer|apply guard_check].
Qed.

Theorem divergent_pair n :
  whnf n env ps g (guarded (target base) loop) = Decline OutOfFuel /\
  defeq 3 env ps g (guarded (target base) loop) (iden base) = Accept true /\
  check_defeq 5 env ps g (guarded (target base) loop) (iden base) = Reject TypeMismatch.
Proof.
  split.
  - destruct n; [reflexivity|]. rewrite erasure by apply loop_scope. apply diverges.
  - rewrite raw_guarded by apply loop_scope. rewrite guard_check. split;reflexivity.
Qed.
End Machine.

Section Declarative.
Context {E U G} (wf:VEnvWF E) (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Theorem loop_invalid : ~ VExprWF E U G (labelled B loop).
Proof.
  intro ok. destruct (VExprWF_app_inv wf valid ok) as [a [b [f _]]].
  destruct (VHasType_lam_inv wf valid f) as [ty h].
  assert (G' : VCtxWF E U (A base::G)) by (split;assumption).
  destruct (VExprWF_app_inv wf G' h) as [D [R [u v]]].
  assert (z : VHasType E U (A base::G) (VBVar 0) (A base)) by
    exact (@VDF_bvar E U _ _ _ (VLookupZero (A base) G)).
  destruct (VIsDefEqU_forallE_inv wf inj G' (VIsDefEq_uniqU wf inj G' z u))
    as [[k clash] _].
  exact (defeq_sort_forallE_inv inj G'
    (VIsDefEqU_trans wf inj G' (ex_intro _ _ clash) (VIsDefEq_uniqU wf inj G' v z))).
Qed.

Theorem guard_invalid a x : ~ VExprWF E U G (labelled B (guard a x)).
Proof.
  intro ok. destruct (VExprWF_app_inv wf valid ok) as [q [r [f _]]].
  destruct (VHasType_app_inv wf valid f) as [d [e [_ bad]]].
  apply loop_invalid. now exists d.
Qed.
End Declarative.

(** Holding the first argument fixed gives the reverse test. The
    second argument can change public acceptance without changing the
    weak-head answer or raw comparison. *)
Theorem first_control env ps g y : Arrows.scoped 0 y ->
  let z := emit bottom (wrap true (target base) (target base) (ident base) y) in
  (forall n, whnf n env ps g z = timed 2 n (iden base)) /\
  (forall n, defeq n env ps g z (iden base) = timed 3 n true).
Proof.
  intros u z. unfold z.
  assert (sc: Arrows.scoped 0 (ident base)) by (cbn;lia).
  split.
  - intros [|n];[reflexivity|]. rewrite project_law by assumption.
    change (whnf n env ps g (out (single base)) = timed 2 (S n) (iden base)).
    rewrite reduction. reflexivity.
  - intro n. rewrite raw_wrap by assumption. reflexivity.
Qed.

Theorem first_change env ps g n :
  let F := fun y => emit bottom (wrap true (target base) (target base) (ident base) y) in
  check_defeq n env ps g (F (ident base)) (iden base) = timed 3 n tt /\
  check_defeq n env ps g (F loop) (iden base) = refused n.
Proof.
  intro F. split.
  - change (check_defeq n env ps g
      (out (branch true (target base) (target base) (single base) (single base)))
      (out (single base)) = timed 3 n tt).
    rewrite checked. reflexivity.
  - assert (h : infer n env ps g (F loop) = refused n).
    { destruct n as [|[|n]]; [reflexivity|reflexivity|].
      change (infer_step (checker (S n) env ps) (S n) env ps true g
        (EApp (EApp (emit bottom (proj true (target base) (target base))) (iden base))
            (emit bottom loop)) = refused (S (S n))).
      cbn [infer_step]. rewrite proj_step,step_id.
      change (infer_step (checker (S n) env ps) (S n) env ps true g (emit bottom loop))
        with (infer (S (S n)) env ps g (emit bottom loop)).
      rewrite loop_infer. unfold refused. destruct (5 <=? S (S n)); reflexivity. }
    unfold check_defeq. rewrite h. unfold refused. destruct (5 <=? n); reflexivity.
Qed.

Print Assumptions wrap.
Print Assumptions loop.
Print Assumptions guard.
Print Assumptions guarded.
Print Assumptions wrap_scope.
Print Assumptions loop_scope.
Print Assumptions guard_scope.
Print Assumptions guard_read.
Print Assumptions core_law.
Print Assumptions project_law.
Print Assumptions erasure.
Print Assumptions diverges.
Print Assumptions unchecked_wrap.
Print Assumptions raw_wrap.
Print Assumptions raw_guarded.
Print Assumptions refused.
Print Assumptions loop_infer.
Print Assumptions guard_infer.
Print Assumptions guard_check.
Print Assumptions contrast.
Print Assumptions divergent_pair.
Print Assumptions loop_invalid.
Print Assumptions guard_invalid.
Print Assumptions first_control.
Print Assumptions first_change.
