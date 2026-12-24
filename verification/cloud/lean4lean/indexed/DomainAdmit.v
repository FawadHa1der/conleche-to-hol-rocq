(** Exact public admission, including the universe guard that can
    still delay rejection after an early domain mismatch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition witness a b :=
  ELam NameAnon BDefault prop
    (ELam NameAnon BDefault (under 0 (src a))
      (ELam NameAnon BDefault (EBVar 1) (term (width b) (good b)))).
Definition proposal a b :=
  InputTheorem BodyChecks.fresh [alpha] (wanted a b) (witness a b).
Definition result_env a b :=
  entry theorem BodyChecks.fresh [alpha] (wanted a b) (witness a b) :: env.

Definition inner a := LIMax LZero (level_of (width a)).
Definition outer a b := LIMax (LSucc LZero) (LIMax (inner a) (inner b)).

Lemma inner_valid a : check_level [alpha] (inner a) = Accept tt.
Proof. apply tower_ok. Qed.

Lemma middle_valid a b : check_level [alpha] (LIMax (inner a) (inner b)) = Accept tt.
Proof.
  assert (wf : forall k, level_wf [alpha] (tower k) = true).
  { induction k;[reflexivity|exact IHk]. }
  unfold check_level,inner,level_of. cbn [level_has_meta level_wf].
  rewrite !guard_meta,!wf. reflexivity.
Qed.

Lemma valid a b : check_level [alpha] (outer a b) = Accept tt.
Proof. apply middle_valid. Qed.

Lemma chart_pi bs A B u v :
  chart bs A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  chart (Build_binding A None :: bs) B = Some (ESort v) -> check_level [alpha] v = Accept tt ->
  chart bs (node A B) = Some (ESort (LIMax u v)).
Proof.
  unfold chart,node. intros xa xu yb yv. cbn [BodyCalc.grade]. unfold exposed.
  now rewrite xa,xu,yb,yv.
Qed.

Lemma wanted_grade a b : chart [] (wanted a b) = Some (ESort (outer a b)).
Proof.
  apply chart_pi;[reflexivity|reflexivity| |apply middle_valid].
  apply chart_pi;try apply inner_valid.
  all: apply chart_pi;[reflexivity|reflexivity|apply ResumeCost.grade|apply level].
Qed.

Lemma actual_grade a bs : chart bs (src a) = Some (ESort (level_of (width a))).
Proof.
  assert (p : forall k ok ctx, chart ctx (products k (domain ok)) = Some (ESort (tower k))).
  { induction k;intros ok ctx;[destruct ok;reflexivity|].
    apply chart_pi;[reflexivity|reflexivity|apply IHk|apply tower_ok]. }
  unfold src. apply chart_pi;[destruct (good a);reflexivity|reflexivity|apply p|apply tower_ok].
Qed.

Lemma term_any bs k ok : chart bs (term k ok) = Some (inferred k ok).
Proof.
  assert (t : nth_error (repeat (Build_binding prop None) k ++ Build_binding (domain ok) None :: bs) k =
    Some (Build_binding (domain ok) None)).
  { rewrite nth_error_app2 by (rewrite repeat_length;lia). now rewrite repeat_length,Nat.sub_diag. }
  pose proof (@lambda_grade k _ k ok t) as h.
  unfold chart,term in *. cbn [BodyCalc.grade]. rewrite h. destruct ok;reflexivity.
Qed.

Lemma witness_grade a b : chart [] (witness a b) = Some (actual a b).
Proof.
  assert (h : chart [Build_binding prop None] (under 0 (src a)) =
    Some (ESort (inner a))).
  { apply chart_pi;[reflexivity|reflexivity|apply actual_grade|apply level]. }
  pose proof (term_any [Build_binding (EBVar 1) None; Build_binding (under 0 (src a)) None;
    Build_binding prop None] (width b) (good b)) as t.
  unfold chart,witness in *. cbn [BodyCalc.grade]. rewrite h,t.
  unfold exposed. rewrite inner_valid. reflexivity.
Qed.

Lemma wanted_scope a b : scoped 0 (wanted a b) = true.
Proof.
  unfold wanted,pair,under,node,dst,goal. cbn [scoped]. rewrite !scope. reflexivity.
Qed.

Lemma witness_scope a b : scoped 0 (witness a b) = true.
Proof.
  assert (p : forall k i, scoped i (products k (domain (good a))) = true).
  { induction k;intro i;[destruct (good a);reflexivity|].
    cbn [products scoped]. rewrite IHk. reflexivity. }
  assert (t : forall k i j, j < i + k -> scoped i (lambdas k (EBVar j)) = true).
  { induction k;intros i j h.
    - cbn [lambdas scoped]. apply Nat.ltb_lt. lia.
    - cbn [lambdas scoped]. rewrite IHk by lia. reflexivity. }
  unfold witness,under,node,src,inferred,ty,term. cbn [scoped].
  rewrite p,t by lia. destruct (good a),(good b);reflexivity.
Qed.

Lemma supported a b :
  core_supported env (actual a b) = true /\ core_supported env (wanted a b) = true.
Proof.
  assert (x : forall c, core_supported env (src c) = true)
    by (intro c;apply ty_supported;destruct (good c);reflexivity).
  assert (y : forall c, core_supported env (dst c) = true)
    by (intro c;apply support).
  unfold actual,wanted,pair,under,node. cbn [core_supported]. rewrite !x,!y. auto.
Qed.

Lemma ready n a b :
  infer (S (S n)) env [alpha] empty_context (wanted a b) = Accept (ESort (outer a b)).
Proof. exact (@BodyCalc.fast n env [alpha] _ empty_context _ (wanted_grade a b)). Qed.

Lemma sort n a b :
  sort_of (checker (S (S n)) env [alpha]) empty_context (wanted a b) = Accept (outer a b).
Proof.
  unfold sort_of. pose proof (ready n a b) as run. unfold infer in run.
  rewrite run. cbn [Syntax.bind]. now rewrite whnf_sort by apply valid.
Qed.

Lemma prefix n a b :
  check_header (S (S n)) env BodyChecks.fresh [alpha] (wanted a b) = Accept tt.
Proof.
  unfold check_header. rewrite wanted_scope,ready.
  cbn [Syntax.bind]. unfold whnf. now rewrite whnf_sort by apply valid.
Qed.

Definition guard_need b := 4 + width b.

Lemma guard f a b :
  quick f (outer a b) = if guard_need b <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold quick,budget,outer,inner,level_of.
  cbn [level_has_meta ZeroFuel.cost right_cost zero].
  rewrite !guard_meta,guard_cost,guard_zero. reflexivity.
Qed.

Lemma proposition n a b :
  check_proposition (S (S n)) env [alpha] (wanted a b) =
    if guard_need b <=? S (S n) then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition. rewrite ready. cbn [Syntax.bind]. unfold whnf.
  rewrite whnf_sort by apply valid.
  change ((z <- level_equiv (S (S n)) (outer a b) LZero ;;
    if z then Accept tt else Reject MalformedDeclaration) =
    if guard_need b <=? S (S n) then Accept tt else Decline OutOfFuel).
  rewrite ZeroFuel.exact,guard. destruct (guard_need b <=? S (S n));reflexivity.
Qed.

Definition total a b := Nat.max (guard_need b) (need a b).

Theorem admission f a b :
  admit f env (proposal a b) =
    if total a b <=? f then
      if good a && good b then Accept (result_env a b) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  assert (low : 4 <= total a b) by (unfold total,guard_need;lia).
  destruct f as [|[|n]].
  - rewrite (proj2 (Nat.leb_gt (total a b) 0) ltac:(lia)).
    unfold proposal,admit,check_header. rewrite wanted_scope. reflexivity.
  - rewrite (proj2 (Nat.leb_gt (total a b) 1) ltac:(lia)).
    unfold proposal,admit,check_header. rewrite wanted_scope. reflexivity.
  - unfold proposal,admit. rewrite prefix,proposition. unfold checked_constant.
    rewrite prefix,witness_scope. unfold check. rewrite sort.
    rewrite (@BodyCalc.fast n env [alpha] (witness a b) empty_context _ (witness_grade a b)).
    cbn [Syntax.bind]. unfold defeq. destruct (supported a b) as [x y].
    rewrite x,y. cbn [andb].
    pose proof (comparison_pair (S (S n)) empty_context a b) as eq. unfold cmp in eq.
    rewrite eq. unfold total.
    destruct (Nat.leb_spec (guard_need b) (S (S n))), (Nat.leb_spec (need a b) (S (S n))),
      (Nat.leb_spec (Nat.max (guard_need b) (need a b)) (S (S n)));try lia;
      destruct (good a && good b);reflexivity.
Qed.

Theorem domain_pass a b : good a = true -> total a b = 3 + Nat.max (charge a) (charge b).
Proof.
  intro h. unfold total,need,guard_need. rewrite h. pose proof (minimum b). lia.
Qed.

Theorem domain_fail a b : good a = false ->
  total a b = Nat.max (4 + width b) (3 + charge a).
Proof. intro h. unfold total,need. now rewrite h. Qed.

Print Assumptions inner_valid.
Print Assumptions middle_valid.
Print Assumptions valid.
Print Assumptions chart_pi.
Print Assumptions wanted_grade.
Print Assumptions actual_grade.
Print Assumptions term_any.
Print Assumptions witness_grade.
Print Assumptions wanted_scope.
Print Assumptions witness_scope.
Print Assumptions supported.
Print Assumptions ready.
Print Assumptions sort.
Print Assumptions prefix.
Print Assumptions guard.
Print Assumptions proposition.
Print Assumptions admission.
Print Assumptions domain_pass.
Print Assumptions domain_fail.
