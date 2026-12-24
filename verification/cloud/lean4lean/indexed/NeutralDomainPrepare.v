(** Certify the successful cases by preparing both occurrences
    of the neutral application. The header needs a conversion
    through the outer delay. The witness uses the original type. *)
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

From Joint Require Import NeutralDomain.
From Joint Require Import NeutralDomainCompare.
From Joint Require Import NeutralDomainAdmit.

Lemma sweep_source a : sweep env [alpha] (src a) = src a.
Proof. unfold src,inferred. rewrite sweep_ty. destruct (good a);reflexivity. Qed.

Lemma sweep_target a : good a = true -> sweep env [alpha] (dst a) = src a.
Proof. intro h. unfold src,dst,goal. rewrite h. apply ResumePrepare.contract_all. Qed.

Lemma same_source a : expr_eqb (src a) (src a) = true.
Proof. unfold src,inferred. rewrite eq_ty. destruct (good a);reflexivity. Qed.

Theorem semantic s a t : good a = true -> agrees t = true ->
  meet (S s) env [alpha] (frame src a t) (frame dst a t) = true.
Proof.
  intros ok yes. cbn [meet]. destruct (expr_eqb _ _);[reflexivity|].
  apply direct. unfold frame,family,node. cbn [sweep].
  rewrite sweep_source,sweep_target,sweep_left,sweep_right by exact ok.
  cbn [expr_eqb]. rewrite same_source,same,yes. reflexivity.
Qed.

Section Compute.
Variables (s n:nat).
Let evaluate := calc ResumeCompare.route (S s) n env [alpha].

Lemma form g A B u v :
  evaluate g A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  evaluate (push_binding g A None) B = Some (ESort v) -> check_level [alpha] v = Accept tt ->
  evaluate g (node A B) = Some (ESort (LIMax u v)).
Proof.
  unfold evaluate,node. intros a hu b hv. cbn [calc].
  now rewrite a,b,!seen by assumption.
Qed.

Lemma abstract g A B u T :
  evaluate g A = Some (ESort u) -> check_level [alpha] u = Accept tt ->
  evaluate (push_binding g A None) B = Some T ->
  evaluate g (lam A B) = Some (node A T).
Proof.
  unfold evaluate,lam. intros a hu b. cbn [calc]. rewrite a,b,seen by assumption. reflexivity.
Qed.

Lemma function_ok a g : good a = true ->
  evaluate g (family a) = Some (ESort (levelF a)).
Proof.
  intro ok. apply form;[|apply level|reflexivity|reflexivity].
  apply (LazyInfer.monotone ResumeCompare.extends),source_ok,ok.
Qed.

Lemma range_ok t g : agrees t = true ->
  evaluate g (allP dst t) = Some (ESort (top t)).
Proof.
  intro h. apply form;[reflexivity|reflexivity| |apply DomainTreeGrade.valid].
  apply (LazyInfer.monotone ResumeCompare.extends),layout_ok;[now right|exact h|reflexivity].
Qed.

Lemma proof_ok t g : agrees t = true ->
  evaluate g (proof_term t) = Some (allP src t).
Proof.
  intro h. apply (abstract (u:=LSucc LZero));[reflexivity|reflexivity|].
  apply (LazyInfer.monotone ResumeCompare.extends),make_ok;[exact h|reflexivity].
Qed.

Lemma see_function a g :
  view (maximal env) (S n) env [alpha] g (Some (family a)) = Some (family a).
Proof.
  unfold view,whnf. assert (h : core_supported env (family a) = true).
  { unfold family,node. cbn [core_supported].
    assert (v : core_supported env (src a) = true) by (apply ty_supported;destruct (good a);reflexivity).
    now rewrite v. }
  rewrite h. change (match whnf_method (checker (S n) env [alpha]) g (family a) with
    | Accept x => Some x | _ => None end = Some (family a)).
  unfold family,node. now rewrite whnf_pi.
Qed.

Lemma atom_ok a A :
  scoped 0 A = true -> meet (S s) env [alpha] (src a) A = true ->
  probe (S n) (ctx A a) (src a) A = true ->
  evaluate (ctx A a) atom = Some prop.
Proof.
  intros h m p. unfold atom,evaluate. cbn [calc].
  assert (functor : calc ResumeCompare.route (S s) n env [alpha] (ctx A a) (EBVar 0) = Some (family a)).
  { change (Some (lift 1 0 (family a)) = Some (family a)).
    rewrite (@closed_lift (family a) 0 1);[reflexivity|].
    unfold family,node. cbn [scoped]. rewrite (@side_scope src (or_introl eq_refl)). reflexivity. }
  assert (arg : calc ResumeCompare.route (S s) n env [alpha] (ctx A a) (EBVar 1) = Some A).
  { change (Some (lift 2 0 A) = Some A). now rewrite (@closed_lift A 0 2). }
  change (BodyCalc.grade core_alpha_eq env [alpha] (bound_context (ctx A a)) (EBVar 0) = Some (family a)) in functor.
  change (BodyCalc.grade core_alpha_eq env [alpha] (bound_context (ctx A a)) (EBVar 1) = Some A) in arg.
  rewrite functor,arg,see_function. unfold family,node. rewrite m.
  change (argument _ _ _ _ _ _ _ _) with (probe (S n) (ctx A a) (src a) A).
  rewrite p. reflexivity.
Qed.

Variables (a:trial) (t:tree).
Hypothesis ok:good a = true.
Hypothesis yes:agrees t = true.
Hypothesis le:S (charge a) <= S (S n).

Lemma signature :
  LazyAdmit.header ResumeCompare.route (S s) n env [alpha] (frame dst a t) =
    Some (ESort (height a t)).
Proof.
  assert (h : evaluate empty_context (frame dst a t) = Some (ESort (height a t))).
  { apply form;[apply (LazyInfer.monotone ResumeCompare.extends),target_ok,ok|apply level| |apply mid_level].
    apply form;[apply function_ok,ok|apply family_level| |apply inside_level].
    apply form;[|reflexivity|apply range_ok,yes|apply top_valid].
    apply atom_ok;[apply scope| |].
    - unfold src,dst. rewrite ok. apply ResumePrepare.semantic.
    - apply ResumeFamily.route_exact. split;[exact ok|unfold charge in le;lia]. }
  unfold LazyAdmit.header. unfold evaluate in h. rewrite h. apply seen,valid.
Qed.

Lemma witness_ok :
  evaluate empty_context (proof_of a t) = Some (frame src a t).
Proof.
  apply (abstract (u:=levelA a));[apply (LazyInfer.monotone ResumeCompare.extends),source_ok,ok|apply level|].
  apply (abstract (u:=levelF a));[apply function_ok,ok|apply family_level|].
  apply (abstract (u:=LZero));[|reflexivity|apply proof_ok,yes].
  apply atom_ok;[apply side_scope;now left|apply direct,same_source|].
  apply ResumeCompare.extends. unfold src. rewrite ok.
  apply (proj2 (LazyThreshold.exact_method Direct (width a) 0 true (S n) (ctx (inferred (width a) true) a))).
  change (cmp (S n) (ctx (inferred (width a) true) a) (inferred (width a) true) (inferred (width a) true) = Accept true).
  apply source_refl. pose proof (minimum a). lia.
Qed.

Lemma passes : budget_t t <= S (S n) ->
  run (S s) n env [proposal a t] = Some (updated a t).
Proof.
  intro h. unfold run. cbn [prepare one proposal]. unfold forecast,LazyAdmit.ready.
  rewrite scope_header,signature,guard.
  unfold budget_t,total in h.
  rewrite (proj2 (Nat.leb_le (3 + spine t) (S (S n))) ltac:(lia)).
  unfold body. pose proof witness_ok as wt. unfold evaluate in wt.
  rewrite scope_term,wt,semantic by assumption.
  assert (more : 4 + fee t <= S (S n)) by lia.
  pose proof (proj2 (predicts (S (S n)) empty_context a t)
    (conj ok (conj yes (conj le more)))) as r.
  unfold probe in r. rewrite r. reflexivity.
Qed.
End Compute.

Theorem exact s n a t out :
  run (S s) n env [proposal a t] = Some out <->
  admit (S (S n)) env (proposal a t) = Accept out.
Proof.
  split.
  - intro p. destruct extended as [tr [E [_ [state formed]]]].
    pose proof (proj1 (ResumeBatch.certified_batch formed state p)) as h.
    cbn [check_declarations] in h.
    destruct (admit _ _ _);[exact h|discriminate..].
  - rewrite admission. destruct (Nat.leb_spec (need a t) (S (S n))) as [le|];[|discriminate].
    destruct (good a && agrees t) eqn:h;[|discriminate]. injection 1 as <-.
    apply andb_true_iff in h as [ok yes]. unfold need in le. rewrite ok in le.
    apply passes;try assumption;lia.
Qed.

Theorem extension n a t : good a = true -> agrees t = true -> need a t <= S (S n) ->
  let out := updated a t in
  check_declarations (S (S n)) env [proposal a t] = Accept out /\
  chunks out /\ exists tr E, length tr = 10 /\ certified out tr E /\
  rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intros ok yes h. destruct extended as [tr [A [len [state formed]]]].
  assert (p : run 1 n env [proposal a t] = Some (updated a t)).
  { apply exact. rewrite admission,(proj2 (Nat.leb_le _ _) h),ok,yes. reflexivity. }
  destruct (ResumeBatch.certified_batch formed state p)
    as (go & blocks & more & E & size & final).
  split;[exact go|]. split;[exact blocks|]. exists (more ++ tr),E.
  split;[now rewrite length_app,size,len|exact final].
Qed.

Print Assumptions sweep_source.
Print Assumptions sweep_target.
Print Assumptions same_source.
Print Assumptions semantic.
Print Assumptions form.
Print Assumptions abstract.
Print Assumptions function_ok.
Print Assumptions range_ok.
Print Assumptions proof_ok.
Print Assumptions see_function.
Print Assumptions atom_ok.
Print Assumptions signature.
Print Assumptions witness_ok.
Print Assumptions passes.
Print Assumptions exact.
Print Assumptions extension.
