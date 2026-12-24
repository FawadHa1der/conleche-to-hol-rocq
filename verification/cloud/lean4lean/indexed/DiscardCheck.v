(** Arbitrary pairwise comparison of saturated projection programs.
    We account for the bounded alpha shortcut, the lambda/lambda
    comparison, and proof irrelevance. The public check validates both
    terms, compares their types, then invokes raw conversion. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows ArrowReader CallReader ArrowControl TreeCheck TreeCheckCall
  TreeCheckProgram Discard DiscardInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition answer t := target (tip t).
Definition equal_type t s := same_shape (answer t) (answer s).
Definition type_cost t s := cost (answer t) (answer s).
Definition direct t s := core_alpha_eq (out t) (out s).
Definition proof_cost a b := S (Nat.max 2 (Nat.max (depth a) (cost a b))).
Definition probe t s :=
  match t,s with
  | single a,single b => S (cost a b)
  | _,_ => proof_cost (answer t) (answer s)
  end.
Definition raw_cost t s := if direct t s then 1 else probe t s.
Definition check_cost t s :=
  followed (good t) (S (demand t))
    (followed (good s) (S (demand s))
      (followed (equal_type t s) (type_cost t s) (raw_cost t s))).
Definition agrees t s := good t && (good s && equal_type t s).

Section Machine.
Context (env:environment) (ps:list name) (g:Syntax.context).

Lemma unchecked_step t n : good t = true ->
  infer_type_method (checker (S (S n)) env ps) g (out t) = Accept (T (answer t)).
Proof.
  change (infer_type_method (checker (S (S n)) env ps) g (out t)) with
    (run_step env ps g (S n) false t).
  unfold answer. induction t as [a|f l x r|i a b x l y r].
  - intro. apply step_id.
  - cbn [good tip]. rewrite !andb_true_iff. intros [[u v] m].
    rewrite ap_step, (l u). cbn [bind]. rewrite id_head,target_pi.
    cbn [bind]. unfold instantiate. rewrite fixed. f_equal. apply shape_expr. exact m.
  - rewrite pass_branch,andb_true_iff. intros [u v].
    rewrite branch_step. cbn [bind tip]. f_equal. exact (tip_match i u v).
Qed.

Lemma short_app f x : run_step env ps g 0 false (ap f x) = Decline OutOfFuel.
Proof.
  revert x. induction f as [a|f l y r|i a b u l v r]; intro x; try reflexivity.
  - rewrite ap_step,l. reflexivity.
  - destruct i; reflexivity.
Qed.

Lemma short_infer t : infer_type_method (checker 1 env ps) g (out t) = Accept (T (answer t)) \/
  infer_type_method (checker 1 env ps) g (out t) = Decline OutOfFuel.
Proof.
  destruct t as [a|f x|i a b x y].
  - left. apply unchecked_id.
  - right. apply short_app.
  - right. destruct i; reflexivity.
Qed.

(** Abstract version for applications outside the terminating grammar. *)
Definition predicts e a :=
  (infer_type_method (checker 1 env ps) g e = Accept (T a) \/
   infer_type_method (checker 1 env ps) g e = Decline OutOfFuel) /\
  forall n, infer_type_method (checker (S (S n)) env ps) g e = Accept (T a).

Theorem slow t s a b :
  core_supported env t = true -> core_supported env s = true ->
  (forall rec n, core_quick rec n g t s = Accept None) ->
  core_is_true s = false -> predicts t a -> predicts s b ->
  forall n, defeq n env ps g t s = timed (proof_cost a b) n (same_shape a b).
Proof.
  intros u v q no [w l] [_ r] [|n]; [reflexivity|].
  unfold defeq. rewrite u,v. cbn [andb].
  change (defeq_method (checker (S n) env ps) g t s) with
    (defeq_step (checker n env ps) n env ps g t s).
  unfold defeq_step,core_true_shortcut. rewrite q,no. cbn [bind andb].
  unfold core_proof_irrel. rewrite unchecked.
  assert (low : forall m, m < 3 ->
    timed (proof_cost a b) m (same_shape a b) = Decline OutOfFuel).
  { intros m k. unfold timed. destruct (Nat.leb_spec (proof_cost a b) m);
      [unfold proof_cost in *;lia|reflexivity]. }
  destruct n as [|[|n]].
  - rewrite low by lia;reflexivity.
  - destruct w as [w|w]; rewrite w; [|rewrite low by lia;reflexivity].
    cbn [bind]. unfold sort_of. rewrite unchecked.
    change (infer_type_method (checker 1 env ps) g (T a)) with
      (infer_step (checker 0 env ps) 0 env ps false g (T a)).
    rewrite read_short. rewrite low by lia;reflexivity.
  - rewrite l,r. cbn [bind]. rewrite sort_tree. cbn [bind]. rewrite proof_level.
    change (defeq_method (inference_only (checker (S (S n)) env ps)) g)
      with (cmp env ps (S (S n)) g).
    rewrite conversion. unfold timed,proof_cost.
    repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
      try reflexivity; lia.
Qed.

Lemma direct_ok t s : direct t s = true -> forall n,
  defeq n env ps g (out t) (out s) = timed 1 n true.
Proof.
  intros h [|n]; [reflexivity|].
  unfold defeq. rewrite !supported. cbn [andb].
  change (defeq_method (checker (S n) env ps) g (out t) (out s)) with
    (defeq_step (checker n env ps) n env ps g (out t) (out s)).
  unfold defeq_step,core_quick. unfold direct in h. now rewrite h.
Qed.

Lemma id_slow a b : direct (single a) (single b) = false -> forall n,
  defeq n env ps g (out (single a)) (out (single b)) =
  timed (S (cost a b)) n (equal_type (single a) (single b)).
Proof.
  assert (e : equal_type (single a) (single b) = same_shape a b).
  { change (same_shape a b && same_shape a b = same_shape a b). apply andb_diag. }
  intros h [|n]; [reflexivity|]. rewrite e.
  unfold defeq. rewrite !supported. cbn [andb].
  change (defeq_method (checker (S n) env ps) g ?t ?s) with
    (defeq_step (checker n env ps) n env ps g t s).
  unfold defeq_step,core_quick. unfold direct in h. rewrite h.
  change (out (single a)) with (ELam NameAnon BDefault (T a) (EBVar 0)).
  change (out (single b)) with (ELam NameAnon BDefault (T b) (EBVar 0)).
  cbn [bind].
  change (defeq_method (inference_only (checker n env ps)) g)
    with (cmp env ps n g).
  rewrite conversion. unfold timed.
  change (S (cost a b) <=? S n) with (cost a b <=? n).
  destruct (Nat.leb_spec (cost a b) n); [|reflexivity].
  destruct (same_shape a b); [|reflexivity].
  destruct n; [pose proof (cost_pos a b);lia|reflexivity].
Qed.

Lemma predictions t : good t = true -> predicts (out t) (answer t).
Proof. intro h. split; [apply short_infer|intro n; now apply unchecked_step]. Qed.

Theorem raw t s : good t = true -> good s = true -> forall n,
  defeq n env ps g (out t) (out s) =
  timed (raw_cost t s) n (direct t s || equal_type t s).
Proof.
  intros l r. unfold raw_cost. destruct (direct t s) eqn:e; [now apply direct_ok|].
  cbn [orb]. destruct t,s; [now apply id_slow|..].
  all: refine (slow (supported _ env) (supported _ env) _ _ (predictions l) (predictions r));
    try reflexivity; intros rec n; unfold core_quick,direct in *; now rewrite e.
Qed.

Theorem checked t s n :
  check_defeq n env ps g (out t) (out s) = report n (check_cost t s) (agrees t s) tt.
Proof.
  unfold check_defeq,check_cost,agrees. rewrite !inference.
  apply next. intro u. apply next. intro v. rewrite type_comparison,(raw u v).
  fold (answer t) (answer s). fold (equal_type t s) (type_cost t s).
  unfold report,timed,followed.
  destruct (equal_type t s); [rewrite orb_true_r|destruct (type_cost t s <=? n);reflexivity].
  repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
    try reflexivity; lia.
Qed.

Theorem check_exact t s n :
  check_defeq n env ps g (out t) (out s) = Accept tt <->
  check_cost t s <= n /\ agrees t s = true.
Proof.
  rewrite checked. unfold report. destruct (Nat.leb_spec (check_cost t s) n),
    (agrees t s); intuition (try lia;congruence).
Qed.
End Machine.

Section Declarative.
Context {E U G} (wf:VEnvWF E) (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Theorem pair_iff t s : agrees t s = true <->
  exists C, VIsDefEq E U G (view t) (view s) C.
Proof.
  unfold agrees,equal_type. rewrite !andb_true_iff,shape_exact. split.
  - intros [u [v w]].
    assert (h : VHasType E U G (view t) (A (answer t))) by (apply typed;assumption).
    rewrite w in h. exists (A (answer s)).
    exact (VDF_proofIrrel (formed U G (answer s) wf) h (@typed E U G wf _ v)).
  - intros [C h].
    pose proof (VIsDefEq_refl_l h) as l. pose proof (VIsDefEq_refl_r h) as r.
    assert (u : good t = true) by (apply (exact_type wf inj valid);now exists C).
    assert (v : good s = true) by (apply (exact_type wf inj valid);now exists C).
    split; [exact u|]. split; [exact v|].
    exact (@syntactic E U wf inj (answer t) (answer s) G valid
      (VIsDefEqU_trans wf inj valid
        (VIsDefEq_uniqU wf inj valid (@typed E U G wf t u) l)
        (VIsDefEq_uniqU wf inj valid r (@typed E U G wf s v)))).
Qed.

Theorem comparison_agreement env ps g t s n :
  check_defeq n env ps g (out t) (out s) = Accept tt <->
  check_cost t s <= n /\ exists C, VIsDefEq E U G (view t) (view s) C.
Proof. now rewrite check_exact,pair_iff. Qed.

Corollary read_agreement env ps g t s n :
  check_defeq n env ps g (out t) (out s) = Accept tt <->
  check_cost t s <= n /\ exists x y,
    read ps (length G) (out t) = Some x /\ read ps (length G) (out s) = Some y /\
    VIsDefEqU E U G x y.
Proof.
  rewrite comparison_agreement. split.
  - intros [k eq]. split; [exact k|]. exists (view t),(view s).
    rewrite !read_out. auto.
  - intros [k [x [y [l [r eq]]]]]. rewrite read_out in l,r.
    injection l as <-. injection r as <-. auto.
Qed.
End Declarative.

Print Assumptions answer.
Print Assumptions equal_type.
Print Assumptions type_cost.
Print Assumptions direct.
Print Assumptions proof_cost.
Print Assumptions probe.
Print Assumptions raw_cost.
Print Assumptions check_cost.
Print Assumptions agrees.
Print Assumptions unchecked_step.
Print Assumptions short_app.
Print Assumptions short_infer.
Print Assumptions predicts.
Print Assumptions slow.
Print Assumptions direct_ok.
Print Assumptions id_slow.
Print Assumptions predictions.
Print Assumptions raw.
Print Assumptions checked.
Print Assumptions check_exact.
Print Assumptions pair_iff.
Print Assumptions comparison_agreement.
Print Assumptions read_agreement.
