(** Exact costs for the dependent-binder trial, over the actual environment
    built in BodyConvertedChecks. Arbitrarily many unused Pi binders
    intervene between the first domain and the final alias comparison.
    The environment supplies zero, one, two or three alias unfoldings. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations.
From Joint Require Import Singleton LimitDecl LimitGate PrefixMatchAlias
  BodyChecks BodyConvertedChecks CrossBase BodyCalc ZeroFuel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive route := Direct | ViaP | ViaQ | ViaR.
Definition alias d :=
  match d with Direct => pbody | ViaP => p u | ViaQ => q | ViaR => r end.
Definition count d := match d with Direct => 0 | ViaP => 1 | ViaQ => 2 | ViaR => 3 end.
Definition domain (ok:bool) := appB (selector u (if ok then 1 else 0)).
Fixpoint wrappers j e := match j with 0 => e | S i => wrap (wrappers i e) end.
Fixpoint lambdas k e :=
  match k with 0 => e | S i => ELam NameAnon BDefault prop (lambdas i e) end.
Fixpoint products k e :=
  match k with 0 => e | S i => EPi NameAnon BDefault prop (products i e) end.

Definition term k ok := ELam NameAnon BDefault (domain ok) (lambdas k (EBVar k)).
Definition ty k ok e := EPi NameAnon BDefault (domain ok) (products k e).
Definition inferred k ok := ty k ok (domain ok).
Definition header d k j ok := ty k ok (wrappers j (alias d)).
Definition example d k j ok :=
  InputTheorem BodyChecks.fresh [alpha] (header d k j ok) (term k ok).
Definition returned d k j ok :=
  entry theorem BodyChecks.fresh [alpha] (header d k j ok) (term k ok) :: env.

Definition chart := grade core_alpha_eq env [alpha].

Lemma wrapper_grade bs d j : chart bs (wrappers j (alias d)) = Some prop.
Proof.
  unfold chart. induction j; [destruct d; reflexivity|].
  cbn [wrappers wrap grade]. now rewrite IHj.
Qed.

Lemma tower_ok k : check_level [alpha] (tower k) = Accept tt.
Proof. induction k; [reflexivity|]. exact IHk. Qed.

Lemma product_grade d j k bs :
  chart bs (products k (wrappers j (alias d))) = Some (ESort (tower k)).
Proof.
  revert bs. induction k as [|k ih];intro bs; [apply wrapper_grade|].
  unfold chart in *. cbn [products grade]. rewrite ih.
  unfold exposed. now rewrite tower_ok.
Qed.

Definition level_of k := LIMax LZero (tower k).

Lemma header_grade d k j ok :
  chart [] (header d k j ok) = Some (ESort (level_of k)).
Proof.
  unfold chart,header,ty. cbn [grade].
  pose proof (product_grade d j k [Build_binding (domain ok) None]) as h.
  unfold chart in h. rewrite h.
  unfold exposed. rewrite tower_ok. destruct ok;reflexivity.
Qed.

Lemma lambda_grade k bs i ok :
  nth_error (repeat (Build_binding prop None) k ++ bs) i =
    Some (Build_binding (domain ok) None) ->
  chart bs (lambdas k (EBVar i)) = Some (products k (domain ok)).
Proof.
  revert bs. induction k as [|k ih];intros bs h.
  - cbn in h. unfold chart. cbn [lambdas grade]. rewrite h.
    destruct ok;reflexivity.
  - unfold chart in *. cbn [lambdas grade].
    rewrite ih; [reflexivity|].
    cbn [repeat] in h. now rewrite repeat_cons, <- app_assoc in h.
Qed.

Lemma term_grade k ok : chart [] (term k ok) = Some (inferred k ok).
Proof.
  assert (t : nth_error (repeat (Build_binding prop None) k ++ [Build_binding (domain ok) None]) k =
    Some (Build_binding (domain ok) None)).
  { rewrite nth_error_app2 by (rewrite repeat_length;lia). now rewrite repeat_length,Nat.sub_diag. }
  pose proof (@lambda_grade k _ k ok t) as h.
  unfold chart,term in *. cbn [grade]. rewrite h. destruct ok;reflexivity.
Qed.

Lemma wrapper_scope d j i : scoped i (wrappers j (alias d)) = true.
Proof.
  induction j; [destruct d;reflexivity|].
  cbn [wrappers wrap scoped]. now rewrite IHj.
Qed.

Lemma header_scope d k j ok : scoped 0 (header d k j ok) = true.
Proof.
  assert (t : forall i, scoped i (products k (wrappers j (alias d))) = true).
  { induction k;intro i; [apply wrapper_scope|].
    cbn [products scoped]. now rewrite IHk. }
  unfold header,ty. cbn [scoped]. rewrite t. destruct ok;reflexivity.
Qed.

Lemma term_scope k ok : scoped 0 (term k ok) = true.
Proof.
  assert (t : forall i a, a < i + k -> scoped i (lambdas k (EBVar a)) = true).
  { induction k;intros i a h.
    - cbn [lambdas scoped]. apply Nat.ltb_lt. lia.
    - cbn [lambdas scoped]. rewrite IHk by lia. reflexivity. }
  unfold term. cbn [scoped]. rewrite t by lia. destruct ok;reflexivity.
Qed.

Lemma wrapper_supported d j :
  core_supported env (wrappers j (alias d)) = true.
Proof.
  induction j; [destruct d;reflexivity|].
  cbn [wrappers wrap core_supported]. now rewrite IHj.
Qed.

Lemma ty_supported k ok e : core_supported env e = true ->
  core_supported env (ty k ok e) = true.
Proof.
  intro t. assert (p : core_supported env (products k e) = true).
  { induction k; [exact t|]. cbn [products core_supported]. now rewrite IHk. }
  unfold ty. cbn [core_supported]. rewrite p. destruct ok;reflexivity.
Qed.

Lemma typed_sort n d k j ok :
  sort_of (checker (S (S n)) env [alpha]) empty_context (header d k j ok) =
  Accept (level_of k).
Proof.
  pose proof (@fast n env [alpha] (header d k j ok) empty_context _ (header_grade d k j ok)) as h.
  unfold infer in h. unfold sort_of. rewrite h. cbn [bind].
  rewrite whnf_sort; [reflexivity|]. exact (tower_ok k).
Qed.

Lemma header_ok n d k j ok :
  check_header (S (S n)) env BodyChecks.fresh [alpha] (header d k j ok) = Accept tt.
Proof.
  unfold check_header. rewrite header_scope.
  rewrite (@fast n env [alpha] (header d k j ok) empty_context _ (header_grade d k j ok)).
  cbn [bind]. unfold whnf. rewrite whnf_sort; [reflexivity|exact (tower_ok k)].
Qed.

Lemma proposition n d k j ok :
  check_proposition (S (S n)) env [alpha] (header d k j ok) =
    if S k <=? S (S n) then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition.
  rewrite (@fast n env [alpha] (header d k j ok) empty_context _ (header_grade d k j ok)).
  cbn [bind]. unfold whnf. rewrite whnf_sort by exact (tower_ok k).
  change ((z <- level_equiv (S (S n)) (level_of k) LZero ;;
    if z then Accept tt else Reject MalformedDeclaration) =
    if S k <=? S (S n) then Accept tt else Decline OutOfFuel).
  rewrite ZeroFuel.exact. unfold quick,budget,level_of.
  cbn [level_has_meta cost zero]. rewrite guard_meta,guard_cost,guard_zero.
  destruct (S k <=? S (S n)); reflexivity.
Qed.

Definition cmp f g x y := defeq_method (checker f env [alpha]) g x y.
Definition ending d k j ok f :=
  b <- cmp f empty_context (inferred k ok) (header d k j ok) ;;
  if b then Accept (returned d k j ok) else Reject TypeMismatch.

Lemma short d k j ok : admit 1 env (example d k j ok) = Decline OutOfFuel.
Proof.
  unfold example,admit,check_header. rewrite header_scope.
  destruct ok;reflexivity.
Qed.

Theorem reduce d k j ok f :
  admit f env (example d k j ok) =
    if Nat.max 2 (S k) <=? f then ending d k j ok f else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]]; [unfold example,admit,check_header; rewrite header_scope;reflexivity|rewrite short; destruct k;reflexivity|].
  unfold example,admit.
  rewrite header_ok,proposition. unfold checked_constant. rewrite header_ok,term_scope.
  unfold check. rewrite typed_sort.
  rewrite (@fast n env [alpha] (term k ok) empty_context _ (term_grade k ok)).
  cbn [Syntax.bind]. unfold defeq.
  assert (x : core_supported env (inferred k ok) = true)
    by (apply ty_supported; destruct ok;reflexivity).
  assert (y : core_supported env (header d k j ok) = true)
    by (apply ty_supported,wrapper_supported).
  rewrite x,y.
  destruct (Nat.leb_spec (S k) (S (S n))), (Nat.leb_spec (Nat.max 2 (S k)) (S (S n)));
    try lia;try reflexivity.
  unfold ending,cmp.
  destruct (defeq_method _ _ _ _) as [[]| |];reflexivity.
Qed.

Print Assumptions wrapper_grade.
Print Assumptions tower_ok.
Print Assumptions product_grade.
Print Assumptions header_grade.
Print Assumptions lambda_grade.
Print Assumptions term_grade.
Print Assumptions wrapper_scope.
Print Assumptions header_scope.
Print Assumptions term_scope.
Print Assumptions wrapper_supported.
Print Assumptions ty_supported.
Print Assumptions typed_sort.
Print Assumptions header_ok.
Print Assumptions proposition.
Print Assumptions short.
Print Assumptions reduce.
