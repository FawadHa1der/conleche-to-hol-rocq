(** Exact public inference for Discard. The first failing constraint
    ends traversal. Its own comparison can run out of fuel, but the
    cost of any later constraint is irrelevant, even for rejection. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows ArrowReader ArrowControl TreeCheck TreeCheckCall
  TreeCheckProgram Discard.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pass a x := good x && match_type a (tip x).
Definition followed (ok:bool) l r := if ok then Nat.max l r else l.
Definition price_arg a x fuel := followed (good x) fuel (price a x).
Fixpoint demand t :=
  match t with
  | single _ => 1
  | ap f x => followed (good f) (demand f) (price_arg (tip f) x (demand x))
  | branch _ a b x y =>
      followed (pass a x) (price_arg a x (demand x)) (price_arg b y (demand y))
  end.

Lemma demand_positive t : 1 <= demand t.
Proof.
  induction t as [a|f l x r|i a b x l y r]; cbn [demand]; [lia| |];
    unfold price_arg, followed; repeat match goal with
    | |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Lemma demand_good t : good t = true -> demand t = budget t.
Proof.
  induction t as [a|f l x r|i a b x l y r]; cbn [demand budget good]; [reflexivity| |];
    unfold fits, price_arg, followed, pass;
    rewrite !andb_true_iff.
  - intros [[u v] w]. rewrite (l u), (r v), u,v. lia.
  - intros [[u v] [w z]]. rewrite (l u), (r v), u,v,w. cbn [andb]. lia.
Qed.

Lemma pass_branch i a b x y :
  good (branch i a b x y) = pass a x && pass b y.
Proof.
  cbn [good]. unfold pass,fits. destruct (good x), (good y), (match_type a (tip x)); reflexivity.
Qed.

Lemma ordinary t : is_eager_reduce_argument (out t) = false.
Proof. destruct t as [a|[a|[a|f x|] y|] z|]; reflexivity. Qed.

Definition report {X} n fuel (ok:bool) (v:X) :=
  if fuel <=? n then if ok then Accept v else Reject TypeMismatch
  else Decline OutOfFuel.

Lemma next {X Y} n l r p q (x:X) (y:Y) (f:X -> result Y) :
  (p = true -> f x = report n r q y) ->
  bind (report n l p x) f = report n (followed p l r) (p && q) y.
Proof.
  intro h. destruct p; [|unfold report,followed; destruct (l <=? n);reflexivity].
  unfold report. destruct (Nat.leb_spec l n).
  - cbn [bind]. rewrite h by reflexivity. unfold report, followed.
    destruct (Nat.leb_spec r n), (Nat.leb_spec (Nat.max l r) n); try reflexivity; lia.
  - unfold followed. destruct (Nat.leb_spec (Nat.max l r) n); [lia|reflexivity].
Qed.

Lemma finish {X Y} n fuel ok (x:X) (y:Y) (f:X -> result Y) :
  (ok = true -> f x = Accept y) ->
  bind (report n fuel ok x) f = report n fuel ok y.
Proof.
  intro h. unfold report. destruct (fuel <=? n), ok; try reflexivity. now apply h.
Qed.

Section Machine.
Context (env:environment) (ps:list name) (g:Syntax.context).

Definition run_step n c t := infer_step (checker n env ps) n env ps c g (out t).

Definition arg n a x :=
  ty <- run_step n true x ;;
  ok <- cmp env ps n g (T a) ty ;;
  require ok TypeMismatch.

Lemma arg_report n a x :
  run_step n true x = report n (demand x) (good x) (T (target (tip x))) ->
  arg n a x = report n (price_arg a x (demand x)) (pass a x) tt.
Proof.
  intro h. unfold arg,price_arg,pass. rewrite h. apply next. intro u.
  rewrite conversion. unfold report, timed, price, match_type.
  destruct (cost a (target (tip x)) <=? n), (same_shape a (target (tip x))); reflexivity.
Qed.

Lemma ap_step n c f x :
  run_step n c (ap f x) =
    (ft <- run_step n c f ;;
     ft <- whnf_method (checker n env ps) g ft ;;
     match ft with
     | EPi _ _ domain body =>
       ignored <- if c then
          atype <- run_step n true x ;;
          ok <- cmp env ps n g domain atype ;; require ok TypeMismatch
          else Accept tt ;;
       Accept (instantiate body (out x))
     | _ => Reject ExpectedPi
     end).
Proof.
  unfold run_step. change (out (ap f x)) with (EApp (out f) (out x)).
  cbn [infer_step]. unfold application_type_defeq. now rewrite ordinary.
Qed.

Lemma proj_step i a b n c :
  infer_step (checker (S n) env ps) (S n) env ps c g (emit bottom (proj i a b)) =
  Accept (T (arr a (arr b (pick i a b)))).
Proof.
  change (emit bottom (proj i a b)) with
    (ELam NameAnon BDefault (T a) (ELam NameAnon BDefault (T b) (EBVar (pick i 1 0)))).
  rewrite !join. cbn [infer_step]. destruct c.
  - rewrite !read_type. cbn [bind]. rewrite !sort_head by apply level_ok.
    destruct i; [change (pick true 1 0) with 1|change (pick false 1 0) with 0];
      cbn [bind nth_error bound_context push_binding binding_type]; now rewrite closed.
  - destruct i; cbn [bind nth_error bound_context push_binding binding_type pick]; now rewrite closed.
Qed.

Lemma branch_step n c i a b x y :
  run_step (S n) c (branch i a b x y) =
    (u <- if c then arg (S n) a x else Accept tt ;;
     v <- if c then arg (S n) b y else Accept tt ;;
     Accept (T (pick i a b))).
Proof.
  unfold run_step at 1.
  change (out (branch i a b x y)) with
    (EApp (EApp (emit bottom (proj i a b)) (out x)) (out y)).
  cbn [infer_step]. rewrite proj_step, join. cbn [bind].
  unfold application_type_defeq. rewrite !ordinary.
  change (whnf_method (checker (S n) env ps) g (EPi NameAnon BDefault (T a) (T (arr b (pick i a b)))))
    with (Accept (EPi NameAnon BDefault (T a) (T (arr b (pick i a b))))).
  cbn [bind]. unfold instantiate. rewrite fixed.
  fold (cmp env ps (S n) g). fold (run_step (S n) true x).
  fold (arg (S n) a x).
  destruct (if c then arg (S n) a x else Accept tt); try reflexivity.
  cbn [bind]. rewrite join.
  change (whnf_method (checker (S n) env ps) g
    (EPi NameAnon BDefault (T b) (T (pick i a b))))
    with (Accept (EPi NameAnon BDefault (T b) (T (pick i a b)))).
  cbn [bind]. now rewrite fixed.
Qed.

Lemma tip_match i a b x y :
  pass a x = true -> pass b y = true ->
  T (pick i a b) = T (target (pick i (tip x) (tip y))).
Proof.
  unfold pass. rewrite !andb_true_iff. intros [_ u] [_ v].
  destruct i; apply shape_expr; assumption.
Qed.

Lemma step_report t n : run_step (S n) true t =
    report (S n) (demand t) (good t) (T (target (tip t))).
Proof.
  induction t as [a|f l x r|i a b x l y r].
  - apply step_id.
  - rewrite ap_step, l. cbn [demand good tip]. rewrite <- andb_assoc.
    apply next. intro u. rewrite id_head,target_pi. cbn [bind].
    unfold instantiate. rewrite fixed. fold (arg (S n) (tip f) x).
    rewrite (arg_report _ r). apply finish. unfold pass. rewrite andb_true_iff.
    intros [_ m]. f_equal. now apply shape_expr.
  - rewrite branch_step, !arg_report by assumption. rewrite pass_branch. cbn [demand tip].
    apply next. intro u. apply finish. intro v. f_equal. exact (tip_match i u v).
Qed.

Lemma short_step t : run_step 0 true t = Decline OutOfFuel.
Proof.
  induction t as [a|f l x r|i a b x l y r].
  - exact (checked_id env ps g a 1).
  - rewrite ap_step,l. reflexivity.
  - unfold run_step. change (out (branch i a b x y)) with
      (EApp (EApp (ELam NameAnon BDefault (T a)
        (ELam NameAnon BDefault (T b) (EBVar (pick i 1 0)))) (out x)) (out y)).
    cbn [infer_step]. now rewrite read_short.
Qed.

Theorem inference t n : infer n env ps g (out t) =
  report n (S (demand t)) (good t) (T (target (tip t))).
Proof.
  destruct n as [|[|n]]; [reflexivity| |apply step_report].
  change (infer 1 env ps g (out t)) with (run_step 0 true t).
  rewrite short_step. pose proof (demand_positive t).
  unfold report. destruct (Nat.leb_spec (S (demand t)) 1); [lia|reflexivity].
Qed.

Theorem infer_exact t n ty :
  infer n env ps g (out t) = Accept ty <->
  S (budget t) <= n /\ good t = true /\ ty = T (target (tip t)).
Proof.
  rewrite inference. unfold report. destruct (good t) eqn:h.
  - rewrite (demand_good h).
    destruct (Nat.leb_spec (S (budget t)) n); intuition (try lia;congruence).
  - destruct (S (demand t) <=? n); intuition congruence.
Qed.

Theorem rejects t n : infer n env ps g (out t) = Reject TypeMismatch <->
  S (demand t) <= n /\ good t = false.
Proof.
  rewrite inference. unfold report.
  destruct (Nat.leb_spec (S (demand t)) n), (good t); intuition (try lia;congruence).
Qed.

Theorem inference_agreement {E U G} (wf:VEnvWF E)
    (inj:DefEqInjectivity E) (valid:VCtxWF E U G) t n :
  (exists ty, infer n env ps g (out t) = Accept ty) <->
  S (budget t) <= n /\ VExprWF E U G (view t).
Proof.
  rewrite (exact_type wf inj valid t). split.
  - intros [ty ok]. apply infer_exact in ok. tauto.
  - intros [k h]. eexists. apply infer_exact. now repeat split.
Qed.
End Machine.

Print Assumptions pass.
Print Assumptions followed.
Print Assumptions price_arg.
Print Assumptions demand.
Print Assumptions demand_positive.
Print Assumptions demand_good.
Print Assumptions pass_branch.
Print Assumptions ordinary.
Print Assumptions report.
Print Assumptions next.
Print Assumptions finish.
Print Assumptions run_step.
Print Assumptions arg.
Print Assumptions arg_report.
Print Assumptions ap_step.
Print Assumptions proj_step.
Print Assumptions branch_step.
Print Assumptions tip_match.
Print Assumptions step_report.
Print Assumptions short_step.
Print Assumptions inference.
Print Assumptions infer_exact.
Print Assumptions rejects.
Print Assumptions inference_agreement.
