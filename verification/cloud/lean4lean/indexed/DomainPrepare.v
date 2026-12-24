(** One sweep suffices simultaneously in the open domain and the
    codomain. The old procedure and the resumed one are unchanged. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma semantic s a b : good a = true -> good b = true ->
  meet (S s) env [alpha] (actual a b) (wanted a b) = true.
Proof.
  intros l r. unfold actual,wanted,pair,under,node. cbn [meet].
  destruct (expr_eqb _ _);[reflexivity|].
  cbn [sweep]. unfold dst,src,goal. rewrite l,r,!contract_all.
  unfold inferred. rewrite !sweep_ty. apply direct.
  cbn [expr_eqb]. rewrite !eq_ty. reflexivity.
Qed.

Lemma seen g n u : check_level [alpha] u = Accept tt ->
  view (maximal env) (S n) env [alpha] g (Some (ESort u)) = Some (ESort u).
Proof.
  intro h. unfold view,whnf.
  change (match whnf_method (checker (S n) env [alpha]) g (ESort u) with
    | Accept a => Some a | _ => None end = Some (ESort u)).
  now rewrite whnf_sort.
Qed.

Section Prepare.
Variables (s n:nat).
Let evaluate := calc LazyCompare.route (S s) n env [alpha].

Lemma eval_pi g A B u v :
  evaluate g A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  evaluate (push_binding g A None) B = Some (ESort v) -> check_level [alpha] v = Accept tt ->
  evaluate g (node A B) = Some (ESort (LIMax u v)).
Proof.
  unfold evaluate,node. intros a hu b hv. cbn [calc].
  now rewrite a,b,!seen by assumption.
Qed.

Lemma eval_lambda g A B u T :
  evaluate g A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  evaluate (push_binding g A None) B = Some T ->
  evaluate g (ELam NameAnon BDefault A B) = Some (node A T).
Proof.
  unfold evaluate. intros a hu b. cbn [calc]. rewrite a,b,seen by assumption. reflexivity.
Qed.

Lemma target_ok g a : good a = true -> evaluate g (dst a) = Some (ESort (level_of (width a))).
Proof. intro h. unfold dst. rewrite h. apply delayed_ok. Qed.

Lemma source_ok g a : good a = true -> evaluate g (src a) = Some (ESort (level_of (width a))).
Proof.
  intro h. unfold src. rewrite h. exact (delayed_ok s n 0 Direct (width a) 0 g).
Qed.

Lemma signature a b : good a = true -> good b = true ->
  LazyAdmit.header ResumeCompare.route (S s) n env [alpha] (wanted a b) =
    Some (ESort (outer a b)).
Proof.
  intros l r. apply (header_more ResumeCompare.extends).
  assert (h : evaluate empty_context (wanted a b) = Some (ESort (outer a b))).
  { apply eval_pi;[reflexivity|reflexivity| |apply middle_valid].
    apply eval_pi;try apply inner_valid.
    all: apply eval_pi;[reflexivity|reflexivity|now apply target_ok|apply level]. }
  unfold LazyAdmit.header. unfold evaluate in h. rewrite h. now apply seen,valid.
Qed.

Lemma term_ok g k : evaluate g (term k true) = Some (inferred k true).
Proof.
  unfold evaluate,term. cbn [calc].
  assert (t : nth_error (repeat (Build_binding prop None) k ++
      Build_binding (domain true) None :: bound_context g) k =
    Some (Build_binding (domain true) None)).
  { rewrite nth_error_app2 by (rewrite repeat_length;lia). now rewrite repeat_length,Nat.sub_diag. }
  pose proof (@lambdas_ok s n k k (push_binding g (domain true) None) t) as h.
  rewrite h. destruct n;reflexivity.
Qed.

Lemma witness_ok a b : good a = true -> good b = true ->
  evaluate empty_context (witness a b) = Some (actual a b).
Proof.
  intros l r. apply (eval_lambda (u:=LSucc LZero));[reflexivity|reflexivity|].
  apply (eval_lambda (u:=inner a));[|apply inner_valid|].
  - apply eval_pi;[reflexivity|reflexivity|now apply source_ok|apply level].
  - apply (eval_lambda (u:=LZero));[reflexivity|reflexivity|].
    unfold src. rewrite r. apply term_ok.
Qed.

Lemma passes a b : good a = true -> good b = true -> total a b <= S (S n) ->
  run (S s) n env [proposal a b] = Some (result_env a b).
Proof.
  intros l r le. unfold run. cbn [prepare one proposal]. unfold forecast,LazyAdmit.ready.
  rewrite wanted_scope,signature,guard by assumption.
  rewrite (proj2 (Nat.leb_le (guard_need b) (S (S n))) ltac:(unfold total in le;lia)).
  unfold body. pose proof (LazyInfer.monotone ResumeCompare.extends (witness_ok l r)) as t.
  rewrite witness_scope,t,semantic by assumption.
  rewrite (domain_pass b l) in le.
  pose proof (proj2 (pair_exact a b (S (S n)) empty_context) (conj l (conj r le))) as h.
  unfold probe in h. rewrite h. reflexivity.
Qed.

Theorem exact a b out :
  run (S s) n env [proposal a b] = Some out <->
  admit (S (S n)) env (proposal a b) = Accept out.
Proof.
  split.
  - intro p. destruct extended as [tr [E [_ [state formed]]]].
    pose proof (proj1 (ResumeBatch.certified_batch formed state p)) as h.
    cbn [check_declarations] in h.
    destruct (admit _ _ _);[exact h|discriminate..].
  - rewrite admission. destruct (Nat.leb_spec (total a b) (S (S n)));[|discriminate].
    destruct (good a && good b) eqn:h;[|discriminate].
    apply andb_true_iff in h as [l r]. injection 1 as <-. now apply passes.
Qed.

Theorem decision a b :
  run (S s) n env [proposal a b] =
  if (good a && good b) && (total a b <=? S (S n)) then Some (result_env a b) else None.
Proof.
  destruct (run (S s) n env [proposal a b]) as [out|] eqn:p.
  - rewrite exact,admission in p.
    destruct (total a b <=? S (S n)),(good a && good b);try discriminate.
    now injection p as <-.
  - destruct (Nat.leb_spec (total a b) (S (S n))), (good a && good b) eqn:h;try reflexivity.
    apply andb_true_iff in h as [l r]. rewrite (passes l r H) in p. discriminate.
Qed.

Theorem extension a b : good a = true -> good b = true -> total a b <= S (S n) ->
  let out := result_env a b in
  check_declarations (S (S n)) env [proposal a b] = Accept out /\
  chunks out /\ exists tr E, length tr = 10 /\ certified out tr E /\
  rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intros l r h. destruct extended as [tr [A [len [state formed]]]].
  destruct (ResumeBatch.certified_batch formed state (passes l r h))
    as (go & blocks & more & E & size & final).
  split;[exact go|]. split;[exact blocks|]. exists (more ++ tr),E.
  split;[now rewrite length_app,size,len|exact final].
Qed.
End Prepare.

Print Assumptions semantic.
Print Assumptions seen.
Print Assumptions eval_pi.
Print Assumptions eval_lambda.
Print Assumptions target_ok.
Print Assumptions source_ok.
Print Assumptions signature.
Print Assumptions term_ok.
Print Assumptions witness_ok.
Print Assumptions passes.
Print Assumptions exact.
Print Assumptions decision.
Print Assumptions extension.
