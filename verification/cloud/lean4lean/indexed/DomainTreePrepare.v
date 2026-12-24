(** A single simultaneous sweep decides the semantic test for the
    whole tree. Positive preparation then coincides with public
    admission for every fuel and positive sweep budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade DomainTreeAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition settled a := ty (width a) (good a) pbody.

Lemma contract_all m d k j ok :
  sweep env [alpha] (delay m (BinderFuel.header d k j ok)) = ty k ok pbody.
Proof.
  induction m as [|m ih].
  - cbn [delay]. unfold BinderFuel.header. rewrite sweep_ty,sweep_wrappers. reflexivity.
  - cbn [delay hold sweep]. rewrite ih. cbn [contract]. unfold instantiate.
    rewrite unused;[reflexivity|]. exact (BinderFuel.header_scope Direct k 0 ok).
Qed.

Lemma sweep_all f h t :
  (forall a, sweep env [alpha] (f a) = h a) ->
  sweep env [alpha] (allP f t) = allP h t.
Proof.
  intro step.
  assert (go : forall i, sweep env [alpha] (layout f i t) = layout h i t).
  { induction t;intro i;cbn [layout node under sweep].
    - now rewrite step.
    - now rewrite IHt1,IHt2. }
  unfold allP,node. cbn [sweep]. now rewrite go.
Qed.

Lemma sweep_left t : sweep env [alpha] (allP src t) = allP src t.
Proof.
  apply sweep_all. intro a. unfold src,inferred. rewrite sweep_ty. destruct (good a);reflexivity.
Qed.

Lemma sweep_right t : sweep env [alpha] (allP dst t) = allP settled t.
Proof. apply sweep_all. intro a. apply contract_all. Qed.

Lemma stationary t : sweep env [alpha] (allP settled t) = allP settled t.
Proof. apply sweep_all. intro a. unfold settled. rewrite sweep_ty. reflexivity. Qed.

Lemma same t : expr_eqb (allP src t) (allP settled t) = agrees t.
Proof.
  assert (go : forall i, expr_eqb (layout src i t) (layout settled i t) = agrees t).
  { induction t;intro i;cbn [layout agrees node under expr_eqb].
    - unfold src,inferred,settled. rewrite Nat.eqb_refl,eq_ty. destruct (good a);reflexivity.
    - rewrite IHt1,IHt2. reflexivity. }
  unfold allP,node. cbn [expr_eqb]. rewrite go. reflexivity.
Qed.

Theorem semantic s t : meet s env [alpha] (allP src t) (allP dst t) =
  match s with 0 => false | S _ => agrees t end.
Proof.
  assert (early : expr_eqb (allP src t) (allP dst t) = false).
  { unfold allP,node. cbn [expr_eqb]. rewrite differs. reflexivity. }
  destruct s as [|s];cbn [meet];rewrite early;[reflexivity|].
  rewrite sweep_left,sweep_right.
  induction s;cbn [meet];rewrite same;[destruct (agrees t);reflexivity|].
  rewrite sweep_left,stationary,IHs. destruct (agrees t);reflexivity.
Qed.

Print Assumptions contract_all.
Print Assumptions sweep_all.
Print Assumptions sweep_left.
Print Assumptions sweep_right.
Print Assumptions stationary.
Print Assumptions same.
Print Assumptions semantic.

Section Prepare.
Variables (s n:nat).
Let evaluate := calc LazyCompare.route (S s) n env [alpha].

Lemma layout_ok f t : side f -> agrees t = true -> forall g i,
  points (bound_context g) i -> evaluate g (layout f i t) = Some (ESort (universe t)).
Proof.
  intros h. induction t as [a|l hl r hr];intros ok g i p.
  - apply eval_pi;[apply at_P,p|reflexivity| |apply level].
    destruct h as [-> | ->];[apply source_ok,ok|apply target_ok,ok].
  - apply andb_true_iff in ok as [x y].
    apply eval_pi;[apply hl;assumption|apply valid|apply hr;[assumption|apply beneath,p]|apply valid].
Qed.

Lemma signature t : agrees t = true ->
  LazyAdmit.header ResumeCompare.route (S s) n env [alpha] (allP dst t) =
    Some (ESort (top t)).
Proof.
  intro ok. apply (header_more ResumeCompare.extends).
  assert (h : evaluate empty_context (allP dst t) = Some (ESort (top t))).
  { apply eval_pi;[reflexivity|reflexivity| |apply valid].
    apply layout_ok;[now right|exact ok|reflexivity]. }
  unfold LazyAdmit.header. unfold evaluate in h. rewrite h. now apply seen,top_valid.
Qed.

Lemma make_ok t : agrees t = true -> forall g i,
  points (bound_context g) i -> evaluate g (make i t) = Some (layout src i t).
Proof.
  induction t as [a|l hl r hr];intros ok g i p.
  - refine (@eval_lambda s n g (EBVar i) (term (width a) (good a)) LZero (src a)
        (@at_P (bound_context g) i p) eq_refl _).
    cbn [agrees] in ok. unfold src. rewrite ok. apply DomainPrepare.term_ok.
  - apply andb_true_iff in ok as [x y].
    refine (@eval_lambda s n g (layout src i l) (make (S i) r) (universe l) (layout src (S i) r)
      _ (valid l) _).
    + apply layout_ok;[now left|exact x|exact p].
    + apply hr;[assumption|apply beneath,p].
Qed.

Lemma witness_ok t : agrees t = true ->
  evaluate empty_context (proof_term t) = Some (allP src t).
Proof.
  intro ok. refine (@eval_lambda s n empty_context prop (make 0 t) (LSucc LZero)
      (layout src 0 t) eq_refl eq_refl _).
  apply make_ok;[exact ok|reflexivity].
Qed.

Lemma passes t : agrees t = true -> total t <= S (S n) ->
  run (S s) n env [claim t] = Some (output t).
Proof.
  intros ok le. unfold run. cbn [prepare one claim]. unfold forecast,LazyAdmit.ready.
  rewrite scoped_header,signature,guard by assumption.
  rewrite (proj2 (Nat.leb_le (spine t) (S (S n))) ltac:(unfold total in le;lia)).
  unfold body. pose proof (LazyInfer.monotone ResumeCompare.extends (witness_ok ok)) as wt.
  rewrite scoped_term,wt,semantic,ok.
  rewrite (positive ok) in le.
  pose proof (proj2 (route_exact (S (S n)) empty_context t) (conj ok le)) as h.
  unfold probe in h. rewrite h. reflexivity.
Qed.

Theorem exact t out :
  run (S s) n env [claim t] = Some out <->
  admit (S (S n)) env (claim t) = Accept out.
Proof.
  split.
  - intro p. destruct extended as [tr [E [_ [state formed]]]].
    pose proof (proj1 (ResumeBatch.certified_batch formed state p)) as h.
    cbn [check_declarations] in h.
    destruct (admit _ _ _);[exact h|discriminate..].
  - rewrite admission. destruct (Nat.leb_spec (total t) (S (S n)));[|discriminate].
    destruct (agrees t) eqn:h;[|discriminate].
    injection 1 as <-. now apply passes.
Qed.

Theorem decision t :
  run (S s) n env [claim t] =
  if agrees t && (total t <=? S (S n)) then Some (output t) else None.
Proof.
  destruct (run (S s) n env [claim t]) as [out|] eqn:p.
  - rewrite exact,admission in p.
    destruct (total t <=? S (S n)),(agrees t);try discriminate. now injection p as <-.
  - destruct (Nat.leb_spec (total t) (S (S n))), (agrees t) eqn:h;try reflexivity.
    rewrite (passes h H) in p. discriminate.
Qed.

Theorem extension t : agrees t = true -> total t <= S (S n) ->
  let out := output t in
  check_declarations (S (S n)) env [claim t] = Accept out /\
  chunks out /\ exists tr E, length tr = 10 /\ certified out tr E /\
  rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intros ok h. destruct extended as [tr [A [len [state formed]]]].
  destruct (ResumeBatch.certified_batch formed state (passes ok h))
    as (go & blocks & more & E & size & final).
  split;[exact go|]. split;[exact blocks|]. exists (more ++ tr),E.
  split;[now rewrite length_app,size,len|exact final].
Qed.
End Prepare.

Print Assumptions layout_ok.
Print Assumptions signature.
Print Assumptions make_ok.
Print Assumptions witness_ok.
Print Assumptions passes.
Print Assumptions exact.
Print Assumptions decision.
Print Assumptions extension.
