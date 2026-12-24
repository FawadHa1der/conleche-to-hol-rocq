(** The argument x in the neutral F x has a proposed type different
    from the declared input of F. This is a genuine comparison while
    synthesizing the header, before the proposition check. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade DomainTreeAdmit DomainTreePrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.


Definition family a := node (src a) prop.
Definition atom := EApp (EBVar 0) (EBVar 1).
Definition frame (f:trial -> expr) a t :=
  node (f a) (node (family a) (node atom (allP f t))).
Definition proof_of a t :=
  lam (src a) (lam (family a) (lam atom (proof_term t))).
Definition proposal a t :=
  InputTheorem BodyChecks.fresh [alpha] (frame dst a t) (proof_of a t).
Definition updated a t :=
  entry theorem BodyChecks.fresh [alpha] (frame dst a t) (proof_of a t) :: env.

Definition levelA a := level_of (width a).
Definition levelF a := LIMax (levelA a) (LSucc LZero).
Definition height a t :=
  LIMax (levelA a) (LIMax (levelF a) (LIMax LZero (top t))).
Definition ctx A a := push_binding (push_binding empty_context A None) (family a) None.

Lemma family_level a : check_level [alpha] (levelF a) = Accept tt.
Proof. apply combine;[apply level|reflexivity]. Qed.
Lemma inside_level t : check_level [alpha] (LIMax LZero (top t)) = Accept tt.
Proof. apply combine;[reflexivity|apply top_valid]. Qed.
Lemma mid_level a t :
  check_level [alpha] (LIMax (levelF a) (LIMax LZero (top t))) = Accept tt.
Proof. apply combine;[apply family_level|apply inside_level]. Qed.
Lemma valid a t : check_level [alpha] (height a t) = Accept tt.
Proof. apply combine;[apply level|apply mid_level]. Qed.

Lemma closed_lift e : forall i k, scoped i e = true -> lift k i e = e.
Proof.
  induction e;intros i k h;cbn [scoped lift] in *;try reflexivity.
  - rewrite (proj2 (Nat.leb_gt i n) (proj1 (Nat.ltb_lt _ _) h)). reflexivity.
  - apply andb_true_iff in h as [u v]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [u v]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [u v]. now rewrite IHe1,IHe2.
  - rewrite !andb_true_iff in h. destruct h as [[u v] w]. now rewrite IHe1,IHe2,IHe3.
  - now rewrite IHe.
  - now rewrite IHe.
Qed.

Lemma function_type a bs : chart bs (family a) = Some (ESort (levelF a)).
Proof. apply chart_pi;[apply actual_grade|apply level|reflexivity|reflexivity]. Qed.

Lemma tail_type bs t : chart bs (allP dst t) = Some (ESort (top t)).
Proof.
  apply chart_pi;[reflexivity|reflexivity|apply layout_grade|apply DomainTreeGrade.valid].
  - now right.
  - reflexivity.
Qed.

Lemma tail_term bs t : chart bs (proof_term t) = Some (allP src t).
Proof.
  apply (chart_lam (u:=LSucc LZero));[reflexivity|reflexivity|apply make_grade;reflexivity].
Qed.

Lemma scope_header a t : scoped 0 (frame dst a t) = true.
Proof.
  unfold frame,family,allP,node. cbn [scoped].
  rewrite (@side_scope dst (or_intror eq_refl)),(@side_scope src (or_introl eq_refl)).
  rewrite layout_scope;[reflexivity|now right|lia].
Qed.

Lemma scope_term a t : scoped 0 (proof_of a t) = true.
Proof.
  unfold proof_of,family,proof_term,lam,node. cbn [scoped].
  rewrite !(@side_scope src (or_introl eq_refl)).
  rewrite make_scope by lia. reflexivity.
Qed.

Lemma supported f a t : side f -> core_supported env (frame f a t) = true.
Proof.
  intro h. unfold frame,family,node. cbn [core_supported].
  assert (v : core_supported env (src a) = true) by
    (apply ty_supported;destruct (good a);reflexivity).
  rewrite (DomainTreeGrade.supported t h),v.
  destruct h as [-> | ->];[rewrite v|unfold dst,goal;rewrite support];reflexivity.
Qed.

Definition test f g := infer f env [alpha] g.

Lemma app_type n a A : scoped 0 A = true ->
  test (S (S n)) (ctx A a) atom =
    (z <- cmp (S n) (ctx A a) (src a) A ;; if z then Accept prop else Reject TypeMismatch).
Proof.
  intro h. unfold test. rewrite infer_step_eq.
  change ((ft <- whnf_method (checker (S n) env [alpha]) (ctx A a) (lift 1 0 (family a)) ;;
    match ft with
    | EPi _ _ D B =>
        unused <- (z <- application_type_defeq (checker (S n) env [alpha]) (ctx A a)
          (EBVar 1) D (lift 2 0 A) ;; require z TypeMismatch) ;;
        Accept (instantiate B (EBVar 1))
    | _ => Reject ExpectedPi end) = (z <- cmp (S n) (ctx A a) (src a) A ;; if z then Accept prop else Reject TypeMismatch)).
  rewrite (@closed_lift A 0 2 h),(@closed_lift (family a) 0 1).
  - unfold family,node at 1. rewrite whnf_pi. cbn [Syntax.bind].
    change (application_type_defeq _ _ _ _ _) with (cmp (S n) (ctx A a) (src a) A).
    destruct (cmp _ _ _ _) as [[|]| |];reflexivity.
  - unfold family,node. cbn [scoped]. rewrite (@side_scope src (or_introl eq_refl)). reflexivity.
Qed.

Definition require_at {X:Type} (r:Syntax.result bool) (x:X) :=
  z <- r ;; if z then Accept x else Reject TypeMismatch.

Section Infer.
Variable n:nat.
Let den := test (S (S n)).

Lemma pi_first g A B u v r :
  den g A = require_at r (ESort u) -> check_level [alpha] u = Accept tt ->
  den (push_binding g A None) B = Accept (ESort v) -> check_level [alpha] v = Accept tt ->
  den g (node A B) = require_at r (ESort (LIMax u v)).
Proof.
  unfold den,test,node. rewrite !infer_step_eq.
  intros x p y q. cbn [infer_step]. rewrite x.
  destruct r as [[|]| |];try reflexivity. cbn [require_at Syntax.bind].
  rewrite whnf_sort,y by exact p. cbn [Syntax.bind]. now rewrite whnf_sort.
Qed.

Lemma pi_last g A B u v r :
  den g A = Accept (ESort u) -> check_level [alpha] u = Accept tt ->
  den (push_binding g A None) B = require_at r (ESort v) -> check_level [alpha] v = Accept tt ->
  den g (node A B) = require_at r (ESort (LIMax u v)).
Proof.
  unfold den,test,node. rewrite !infer_step_eq.
  intros x p y q. cbn [infer_step]. rewrite x. cbn [Syntax.bind].
  rewrite whnf_sort,y by exact p.
  destruct r as [[|]| |];try reflexivity. cbn [require_at Syntax.bind]. now rewrite whnf_sort.
Qed.

Lemma lambda_ok g A B u T :
  den g A = Accept (ESort u) -> check_level [alpha] u = Accept tt ->
  den (push_binding g A None) B = Accept T ->
  den g (lam A B) = Accept (node A T).
Proof.
  unfold den,test,lam. rewrite !infer_step_eq.
  intros x p y. cbn [infer_step]. rewrite x. cbn [Syntax.bind].
  rewrite whnf_sort,y by exact p. reflexivity.
Qed.

Theorem synth a t :
  den empty_context (frame dst a t) =
    require_at (cmp (S n) (ctx (dst a) a) (src a) (dst a)) (ESort (height a t)).
Proof.
  apply pi_last;[apply BodyCalc.fast,ResumeCost.grade|apply level| |apply mid_level].
  apply pi_last;[apply BodyCalc.fast,function_type|apply family_level| |apply inside_level].
  apply pi_first;[apply app_type,scope|reflexivity|apply BodyCalc.fast,tail_type|apply top_valid].
Qed.

Lemma source_refl k ok g f : 2 + k <= f ->
  cmp f g (inferred k ok) (inferred k ok) = Accept true.
Proof.
  intro le. rewrite reflexive_total. rewrite (proj2 (Nat.leb_le _ _));[reflexivity|].
  unfold reflexive_fee. destruct (k <=? 118);lia.
Qed.

Lemma witness a t : charge a <= S n ->
  den empty_context (proof_of a t) = Accept (frame src a t).
Proof.
  intro le.
  apply (lambda_ok (u:=levelA a));[apply BodyCalc.fast,actual_grade|apply level|].
  apply (lambda_ok (u:=levelF a));[apply BodyCalc.fast,function_type|apply family_level|].
  apply (lambda_ok (u:=LZero));[|reflexivity|apply BodyCalc.fast,tail_term].
  unfold den. change (test (S (S n)) (ctx (src a) a) atom = Accept prop). rewrite app_type by (apply side_scope;now left).
  unfold src. rewrite source_refl;[reflexivity|pose proof (minimum a);lia].
Qed.
End Infer.

Print Assumptions family_level.
Print Assumptions inside_level.
Print Assumptions mid_level.
Print Assumptions valid.
Print Assumptions closed_lift.
Print Assumptions function_type.
Print Assumptions tail_type.
Print Assumptions tail_term.
Print Assumptions scope_header.
Print Assumptions scope_term.
Print Assumptions supported.
Print Assumptions app_type.
Print Assumptions pi_first.
Print Assumptions pi_last.
Print Assumptions lambda_ok.
Print Assumptions synth.
Print Assumptions source_refl.
Print Assumptions witness.
