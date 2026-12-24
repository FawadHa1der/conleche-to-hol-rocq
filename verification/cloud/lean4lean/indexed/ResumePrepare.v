(** One semantic sweep contracts the whole delay stack. A general
    admission success theorem then yields both directions of the
    threshold criterion and an extended certified history. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma unused e : forall i v, scoped i e = true -> subst i v e = e.
Proof.
  induction e;intros i v h;cbn [scoped subst] in *;try reflexivity.
  - apply Nat.ltb_lt in h. destruct (Nat.eqb_spec n i),(Nat.ltb_spec i n);try lia;reflexivity.
  - apply andb_true_iff in h as [a b]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [a p]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [a p]. now rewrite IHe1,IHe2.
  - rewrite !andb_true_iff in h. destruct h as [[a p] q]. now rewrite IHe1,IHe2,IHe3.
  - now rewrite IHe.
  - now rewrite IHe.
Qed.

Lemma contract_all m d k j :
  sweep env [alpha] (delay m (BinderFuel.header d k j true)) = inferred k true.
Proof.
  induction m as [|m ih].
  - cbn [delay]. unfold BinderFuel.header. rewrite sweep_ty,sweep_wrappers. reflexivity.
  - cbn [delay hold sweep]. rewrite ih. cbn [contract]. unfold instantiate.
    rewrite unused;[reflexivity|]. exact (header_scope Direct k 0 true).
Qed.

Lemma semantic b m d k j :
  meet (S b) env [alpha] (inferred k true) (goal m d k j true) = true.
Proof.
  unfold goal. cbn [meet]. rewrite contract_all.
  unfold inferred. rewrite sweep_ty. apply direct. rewrite eq_ty. reflexivity.
Qed.

Section Family.
Variables (b n:nat).
Let evaluate := LazyInfer.calc LazyCompare.route (S b) n env [alpha].

Lemma delayed_ok m d k j g :
  evaluate g (delay m (BinderFuel.header d k j true)) = Some (ESort (level_of k)).
Proof.
  unfold evaluate. revert g. induction m as [|m ih];intro g.
  - cbn [delay BinderFuel.header ty calc]. rewrite products_ok,tower_view.
    destruct n;reflexivity.
  - cbn [delay hold calc]. rewrite ih. destruct n;reflexivity.
Qed.

Lemma signature m d k j :
  LazyAdmit.header ResumeCompare.route (S b) n env [alpha] (goal m d k j true) =
    Some (ESort (level_of k)).
Proof.
  apply (header_more ResumeCompare.extends).
  unfold LazyAdmit.header,goal. rewrite delayed_ok. unfold view,whnf.
  change (match whnf_method (checker (S (S n)) env [alpha]) empty_context (ESort (level_of k)) with
    | Accept a => Some a | _ => None end = Some (ESort (level_of k))).
  now rewrite whnf_sort by apply level.
Qed.

Lemma passes m d k j : cost m d k j true <= S (S n) ->
  run (S b) n env [claim m d k j true] = Some (output m d k j true).
Proof.
  intro h. unfold run. cbn [prepare one claim]. unfold forecast,LazyAdmit.ready.
  assert (a : scoped 0 (goal m d k j true) = true) by apply scope.
  rewrite a,signature,guard by (unfold cost in h;lia).
  unfold body. pose proof (LazyInfer.monotone ResumeCompare.extends (term_ok b n k)) as t.
  rewrite term_scope,t,semantic.
  pose proof (proj2 (route_exact (S (S n)) m d k j true empty_context) (conj eq_refl h)) as r.
  unfold probe in r. rewrite r. reflexivity.
Qed.

Theorem exact m d k j ok out :
  run (S b) n env [claim m d k j ok] = Some out <->
  admit (S (S n)) env (claim m d k j ok) = Accept out.
Proof.
  split.
  - intro p. destruct extended as [tr [E [_ [state formed]]]].
    pose proof (proj1 (ResumeBatch.certified_batch formed state p)) as h.
    cbn [check_declarations] in h.
    destruct (admit _ _ _);[exact h|discriminate..].
  - rewrite admission. destruct (Nat.leb_spec (cost m d k j ok) (S (S n))),ok;
      try discriminate. injection 1 as <-. now apply passes.
Qed.

Theorem decision m d k j ok :
  run (S b) n env [claim m d k j ok] =
  if ok && (cost m d k j ok <=? S (S n)) then Some (output m d k j ok) else None.
Proof.
  destruct (run (S b) n env [claim m d k j ok]) as [out|] eqn:r.
  - rewrite exact,admission in r. destruct (cost m d k j ok <=? S (S n)),ok;try discriminate.
    now injection r as <-.
  - destruct (Nat.leb_spec (cost m d k j ok) (S (S n))),ok;try reflexivity.
    rewrite (passes H) in r. discriminate.
Qed.

Theorem extension m d k j : cost m d k j true <= S (S n) ->
  let out := output m d k j true in
  check_declarations (S (S n)) env [claim m d k j true] = Accept out /\
  chunks out /\ exists tr E, length tr = 10 /\ certified out tr E /\
  rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intro h. destruct extended as [tr [A [len [state formed]]]].
  destruct (ResumeBatch.certified_batch formed state (passes h))
    as (go & blocks & more & E & size & final).
  split;[exact go|]. split;[exact blocks|]. exists (more ++ tr),E.
  split;[now rewrite length_app,size,len|exact final].
Qed.
End Family.

Print Assumptions unused.
Print Assumptions contract_all.
Print Assumptions semantic.
Print Assumptions delayed_ok.
Print Assumptions signature.
Print Assumptions passes.
Print Assumptions exact.
Print Assumptions decision.
Print Assumptions extension.

(** The old test fails at every budget, even on positive selectors,
    unless the two exposed product types can pass by alpha alone. *)
Theorem strict b n m d k j ok : easy d j ok = false ->
  preflight b n env [claim m d k j ok] = None.
Proof.
  intro h. unfold preflight. cbn [prepare one claim]. unfold forecast.
  destruct (LazyAdmit.ready _ _ _ _ _ _ _ _ _) eqn:r;[|reflexivity].
  unfold LazyAdmit.ready in r. apply andb_true_iff in r as [_ r].
  destruct (LazyAdmit.header _ _ _ _ _ _) as [[]|];try discriminate.
  destruct (quick _ _) as [[]| |];try discriminate.
  unfold body in r. apply andb_true_iff in r as [_ r].
  destruct (calc _ _ _ _ _ _ _) as [t|] eqn:x;[|discriminate].
  pose proof (LazyInfer.fast lazy_reliable x) as fn.
  rewrite (@BodyCalc.fast n env [alpha] _ empty_context _ (term_grade k ok)) in fn.
  injection fn as <-. apply andb_true_iff in r as [_ r].
  pose proof (@prior_fails (S (S n)) m d k j ok empty_context h) as no.
  unfold LazyThreshold.probe in no. congruence.
Qed.

(** Outer and inner delays of the same length need not cost the same.
    The extra cost of moving the delays inside can be arbitrarily large. *)
Theorem separation k :
  cost k ViaP k 0 true = k + 4 /\
  cost 0 ViaP k k true = Nat.max (k + 4) (k + k + 3) /\
  admit (k + 4) env (claim k ViaP k 0 true) = Accept (output k ViaP k 0 true) /\
  (2 <= k -> admit (k + 4) env (claim 0 ViaP k k true) = Decline OutOfFuel).
Proof.
  assert (outer : cost k ViaP k 0 true = k + 4).
  { change (Nat.max (3 + Nat.max k k) (k + 4) = k + 4). lia. }
  assert (inner : cost 0 ViaP k k true = Nat.max (k + 4) (k + k + 3)).
  { change (Nat.max (3 + Nat.max k 0) (k + Nat.max 4 (k + 3)) = Nat.max (k + 4) (k + k + 3)). lia. }
  split;[exact outer|]. split;[exact inner|]. rewrite !admission,outer,inner,Nat.leb_refl.
  split;[reflexivity|]. intro h.
  rewrite (proj2 (Nat.leb_gt (Nat.max (k + 4) (k + k + 3)) (k + 4)) ltac:(lia)).
  reflexivity.
Qed.

Print Assumptions strict.
Print Assumptions separation.
