(** For each route in the alias trial, successful preparation
    coincides with successful public admission for every positive
    number of sweeps and every public budget at least two. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks ConvertSweep ConvertFamily
  Expose AutoGate ZeroFuel BodyCalc PositiveCompare PositiveInfer PositiveAdmit PositiveBatch
  LazyCompare LazyInfer LazyAdmit LazyBatch
  BinderFuel BinderFuelBase BinderFuelResult LazyThreshold.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Preparation.
Variables (b n:nat).
Let evaluate := LazyInfer.calc LazyCompare.route (S b) n env [alpha].

Lemma wrappers_ok g d j :
  evaluate g (wrappers j (alias d)) = Some prop.
Proof.
  unfold evaluate. induction j;[destruct d,n;reflexivity|].
  cbn [wrappers wrap calc]. rewrite IHj. destruct n;reflexivity.
Qed.

Lemma tower_view k g m :
  view (maximal env) (S m) env [alpha] g (Some (ESort (tower k))) =
  Some (ESort (tower k)).
Proof.
  unfold view,whnf. change (
    match whnf_method (checker (S m) env [alpha]) g (ESort (tower k)) with
    | Accept a => Some a | _ => None end = Some (ESort (tower k))).
  now rewrite whnf_sort by apply tower_ok.
Qed.

Lemma products_ok d k j : forall g,
  evaluate g (products k (wrappers j (alias d))) = Some (ESort (tower k)).
Proof.
  induction k;intro g;[apply wrappers_ok|].
  unfold evaluate in *. cbn [products calc]. rewrite IHk,tower_view. reflexivity.
Qed.

Lemma signature d k j :
  LazyAdmit.header LazyCompare.route (S b) n env [alpha] (header d k j true) =
    Some (ESort (level_of k)).
Proof.
  unfold LazyAdmit.header,header,ty. cbn [calc].
  pose proof (products_ok d k j (push_binding empty_context (domain true) None)) as h.
  unfold evaluate in h. rewrite h,tower_view.
  assert (dom : view (maximal env) (S n) env [alpha] empty_context
           (calc LazyCompare.route (S b) n env [alpha] empty_context (domain true)) = Some prop)
    by (destruct n;reflexivity).
  rewrite dom. unfold view,whnf.
  change (match whnf_method (checker (S (S n)) env [alpha]) empty_context (ESort (level_of k)) with
    | Accept a => Some a | _ => None end = Some (ESort (level_of k))).
  rewrite whnf_sort;[reflexivity|apply tower_ok].
Qed.

Lemma lambdas_ok k i : forall g,
  nth_error (repeat (Build_binding prop None) k ++ bound_context g) i =
    Some (Build_binding (domain true) None) ->
  evaluate g (lambdas k (EBVar i)) = Some (products k (domain true)).
Proof.
  unfold evaluate. induction k as [|k ih];intros g h.
  - cbn in h. cbn [lambdas calc BodyCalc.grade]. rewrite h. reflexivity.
  - cbn [lambdas calc]. rewrite ih;[reflexivity|].
    cbn [repeat] in h. now rewrite repeat_cons,<-app_assoc in h.
Qed.

Lemma term_ok k : evaluate empty_context (term k true) = Some (inferred k true).
Proof.
  unfold evaluate,term. cbn [calc].
  assert (t : nth_error (repeat (Build_binding prop None) k ++ [Build_binding (domain true) None]) k =
    Some (Build_binding (domain true) None)).
  { rewrite nth_error_app2 by (rewrite repeat_length;lia). now rewrite repeat_length,Nat.sub_diag. }
  pose proof (@lambdas_ok k k (push_binding empty_context (domain true) None) t) as h.
  unfold evaluate in h. rewrite h. destruct n;reflexivity.
Qed.

Lemma semantic d k j :
  meet (S b) env [alpha] (inferred k true) (header d k j true) = true.
Proof.
  unfold inferred,header. cbn [meet].
  rewrite eq_ty,!sweep_ty,sweep_wrappers.
  destruct (expr_eqb _ _);[reflexivity|]. apply direct. rewrite eq_ty. reflexivity.
Qed.

Lemma guard k : S k <= S (S n) -> quick (S (S n)) (level_of k) = Accept true.
Proof.
  intro le. unfold quick,budget,level_of. cbn [cost zero level_has_meta].
  now rewrite guard_meta,guard_cost,guard_zero,(proj2 (Nat.leb_le _ _) le).
Qed.

Lemma passes d k j : threshold d k j true <= S (S n) ->
  preflight (S b) n env [example d k j true] = Some (returned d k j true).
Proof.
  intro h. pose proof (proj1 (thresholds d k j true)) as low.
  unfold preflight. cbn [prepare one example]. unfold forecast,ready.
  rewrite header_scope,signature,guard by lia. unfold body.
  pose proof (term_ok k) as t. unfold evaluate in t.
  rewrite term_scope,t,semantic.
  pose proof (sufficient empty_context h) as r. unfold probe in r.
  rewrite r. reflexivity.
Qed.

Theorem optimal d k j ok out :
  preflight (S b) n env [example d k j ok] = Some out <->
  admit (S (S n)) env (example d k j ok) = Accept out.
Proof.
  split.
  - intro p. destruct extended as [tr [E [_ [state formed]]]].
    pose proof (proj1 (certified_batch formed state p)) as h.
    cbn [check_declarations] in h.
    destruct (admit _ _ _);[exact h|discriminate..].
  - rewrite accepted_iff. intros [-> [le ->]]. now apply passes.
Qed.

Theorem decision d k j ok :
  preflight (S b) n env [example d k j ok] =
  if ok && (threshold d k j ok <=? S (S n)) then Some (returned d k j ok) else None.
Proof.
  destruct ok;cbn [andb].
  - destruct (Nat.leb_spec (threshold d k j true) (S (S n)));[now apply passes|].
    destruct (preflight _ _ _ _) as [out|] eqn:h;[|reflexivity].
    rewrite optimal,accepted_iff in h. lia.
  - destruct (preflight _ _ _ _) as [out|] eqn:h;[|reflexivity].
    rewrite optimal,accepted_iff in h. now destruct h.
Qed.

Theorem extension d k j : threshold d k j true <= S (S n) ->
  let out := returned d k j true in
  check_declarations (S (S n)) env [example d k j true] = Accept out /\
  chunks out /\ exists tr E, length tr = 10 /\ certified out tr E /\
  rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intro le. destruct extended as [tr [E [len [state formed]]]].
  destruct (certified_batch formed state (passes le))
    as (run & blocks & tail & A & size & final).
  split;[exact run|]. split;[exact blocks|].
  exists (tail ++ tr),A. rewrite length_app,len,size. exact (conj eq_refl final).
Qed.
End Preparation.


(** The previous preparation misses the whole positive-depth
    subfamily, even when given additional sweeps and checker fuel. *)
Theorem old_limit b n d k j : 0 < count d ->
  PositiveBatch.prepare b n env [example d k j true] = None.
Proof.
  intro h. cbn [PositiveBatch.prepare PositiveBatch.one example].
  unfold PositiveBatch.forecast.
  destruct (PositiveAdmit.ready _ _ _ _ _ _ _ _) eqn:q;[|reflexivity].
  unfold PositiveAdmit.ready in q. apply andb_true_iff in q as [_ q].
  destruct (PositiveAdmit.header _ _ _ _ _) as [[]|];try discriminate.
  destruct (quick _ _) as [[]| |];try discriminate.
  unfold PositiveAdmit.body in q. apply andb_true_iff in q as [_ q].
  destruct (PositiveInfer.calc _ _ _ _ _ _) as [t|] eqn:x;[|discriminate].
  pose proof (PositiveInfer.fast x) as run.
  rewrite (@BodyCalc.fast n env [alpha] _ empty_context _ (term_grade k true)) in run.
  injection run as <-.
  apply andb_true_iff in q as [_ q].
  pose proof (strict k j (S (S n)) empty_context h) as no. unfold prior in no.
  congruence.
Qed.

Print Assumptions wrappers_ok.
Print Assumptions tower_view.
Print Assumptions products_ok.
Print Assumptions signature.
Print Assumptions lambdas_ok.
Print Assumptions term_ok.
Print Assumptions semantic.
Print Assumptions guard.
Print Assumptions passes.
Print Assumptions optimal.
Print Assumptions decision.
Print Assumptions extension.
Print Assumptions old_limit.
