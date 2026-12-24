(** The public checker can synthesize the entire tree from fuel two.
    Keep the binding of P explicit at every recursive call. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition lam A B := ELam NameAnon BDefault A B.

Fixpoint make i t :=
  match t with
  | Tip a => lam (EBVar i) (term (width a) (good a))
  | Fork l r => lam (layout src i l) (make (S i) r)
  end.

Definition proof_term t := lam prop (make 0 t).
Definition claim t :=
  InputTheorem BodyChecks.fresh [alpha] (allP dst t) (proof_term t).
Definition output t :=
  entry theorem BodyChecks.fresh [alpha] (allP dst t) (proof_term t) :: env.

Fixpoint universe t :=
  match t with
  | Tip a => inner a
  | Fork l r => LIMax (universe l) (universe r)
  end.
Definition top t := LIMax (LSucc LZero) (universe t).

Lemma combine u v :
  check_level [alpha] u = Accept tt -> check_level [alpha] v = Accept tt ->
  check_level [alpha] (LIMax u v) = Accept tt.
Proof.
  unfold check_level,require. cbn [level_has_meta level_wf].
  destruct (level_has_meta u),(level_has_meta v),(level_wf [alpha] u),(level_wf [alpha] v);
    try discriminate;reflexivity.
Qed.

Lemma valid t : check_level [alpha] (universe t) = Accept tt.
Proof. induction t;[apply inner_valid|now apply combine]. Qed.

Lemma top_valid t : check_level [alpha] (top t) = Accept tt.
Proof. apply valid. Qed.

Definition points bs i := nth_error bs i = Some (Build_binding prop None).

Lemma at_P bs i : points bs i -> chart bs (EBVar i) = Some prop.
Proof. unfold points,chart. intro h. cbn [BodyCalc.grade]. rewrite h. reflexivity. Qed.

Lemma beneath bs i A : points bs i -> points (Build_binding A None :: bs) (S i).
Proof. exact (fun h => h). Qed.

Definition side (f:trial -> expr) := f = src \/ f = dst.

Lemma layout_grade t f : side f -> forall bs i,
  points bs i -> chart bs (layout f i t) = Some (ESort (universe t)).
Proof.
  intro h. induction t as [a|l hl r hr];intros bs i p.
  - apply chart_pi;[now apply at_P|reflexivity| |apply level].
    destruct h as [-> | ->];[apply actual_grade|apply ResumeCost.grade].
  - apply chart_pi;[now apply hl|apply valid|apply hr,beneath,p|apply valid].
Qed.

Lemma chart_lam bs A B u T :
  chart bs A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  chart (Build_binding A None :: bs) B = Some T ->
  chart bs (lam A B) = Some (node A T).
Proof.
  unfold chart,lam. intros a hu b. cbn [BodyCalc.grade].
  unfold exposed. rewrite a,hu,b. reflexivity.
Qed.

Lemma make_grade t : forall bs i,
  points bs i -> chart bs (make i t) = Some (layout src i t).
Proof.
  induction t as [a|l hl r hr];intros bs i p.
  - apply (chart_lam (u:=LZero));[now apply at_P|reflexivity|apply term_any].
  - apply (chart_lam (u:=universe l));[apply layout_grade|apply valid|apply hr,beneath,p].
    + now left.
    + exact p.
Qed.

Lemma header_grade t : chart [] (allP dst t) = Some (ESort (top t)).
Proof.
  apply chart_pi;[reflexivity|reflexivity|apply layout_grade|apply valid].
  - now right.
  - reflexivity.
Qed.

Lemma term_grade t : chart [] (proof_term t) = Some (allP src t).
Proof. apply (chart_lam (u:=LSucc LZero));[reflexivity|reflexivity|apply make_grade;reflexivity]. Qed.

Lemma side_scope f : side f -> forall n a, scoped n (f a) = true.
Proof.
  intros [-> | ->] n a;[|apply scope].
  assert (p : forall k i, scoped i (products k (domain (good a))) = true).
  { induction k;intro i;[destruct (good a);reflexivity|].
    cbn [products scoped]. rewrite IHk. reflexivity. }
  unfold src,inferred,ty. cbn [scoped]. rewrite p. destruct (good a);reflexivity.
Qed.

Lemma layout_scope f t : side f -> forall n i, i < n -> scoped n (layout f i t) = true.
Proof.
  intro h. induction t;intros n i p.
  - cbn [layout under node scoped]. rewrite (proj2 (Nat.ltb_lt _ _) p),side_scope by exact h. reflexivity.
  - cbn [layout node scoped]. rewrite IHt1,IHt2 by lia. reflexivity.
Qed.

Lemma term_scope_any n k ok : scoped n (term k ok) = true.
Proof.
  assert (t : forall i j, j < i + k -> scoped i (lambdas k (EBVar j)) = true).
  { induction k;intros i j h.
    - cbn [lambdas scoped]. apply Nat.ltb_lt. lia.
    - cbn [lambdas scoped]. rewrite IHk by lia. reflexivity. }
  unfold term. cbn [scoped]. rewrite t by lia. destruct ok;reflexivity.
Qed.

Lemma make_scope t : forall n i, i < n -> scoped n (make i t) = true.
Proof.
  induction t;intros n i p.
  - cbn [make lam scoped]. rewrite (proj2 (Nat.ltb_lt _ _) p),term_scope_any. reflexivity.
  - cbn [make lam scoped]. rewrite layout_scope;[rewrite IHt2 by lia;reflexivity|now left|exact p].
Qed.

Lemma scoped_header t : scoped 0 (allP dst t) = true.
Proof.
  unfold allP,node. cbn [scoped]. rewrite layout_scope;[reflexivity|now right|lia].
Qed.

Lemma scoped_term t : scoped 0 (proof_term t) = true.
Proof. unfold proof_term,lam. cbn [scoped]. rewrite make_scope by lia. reflexivity. Qed.

Lemma supported f t : side f -> core_supported env (allP f t) = true.
Proof.
  intro h. assert (p : forall i, core_supported env (layout f i t) = true).
  { induction t;intro i.
    - cbn [layout under node core_supported].
      assert (u : core_supported env (f a) = true).
      { destruct h as [-> | ->];[apply ty_supported;destruct (good a);reflexivity|apply support]. }
      now rewrite u.
    - cbn [layout node core_supported]. now rewrite IHt1,IHt2. }
  unfold allP,node. cbn [core_supported]. now rewrite p.
Qed.

Print Assumptions combine.
Print Assumptions valid.
Print Assumptions top_valid.
Print Assumptions at_P.
Print Assumptions beneath.
Print Assumptions layout_grade.
Print Assumptions chart_lam.
Print Assumptions make_grade.
Print Assumptions header_grade.
Print Assumptions term_grade.
Print Assumptions side_scope.
Print Assumptions layout_scope.
Print Assumptions term_scope_any.
Print Assumptions make_scope.
Print Assumptions scoped_header.
Print Assumptions scoped_term.
Print Assumptions supported.
