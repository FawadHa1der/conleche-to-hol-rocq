(** Exact expression-level form of the remaining admission question.
    Two tests at the empty context suffice. The statement does not
    mention proposed names, installation, classifications or batches. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Generated CallReader LimitGate PrefixMatchRead
  PrefixMatchBridge PrefixMatchAlias.
From Grove Require SelectorLocal.
From FibreCheck Require Origin.
From Reach Require Batch Gap OracleStep.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition passes f env ps a :=
  names_unique ps = true /\
  exists t u, infer f env ps empty_context a = Accept t /\
      whnf f env ps empty_context t = Accept (ESort u).

Definition headers env E := forall f ps a A,
  read ps 0 a = Some A -> passes f env ps a ->
  VIsType E (length ps) [] A.

Definition bodies env E := forall f ps a A x X,
  read ps 0 a = Some A -> passes f env ps a ->
  read ps 0 x = Some X -> check f env ps empty_context x a = Accept tt ->
  VHasType E (length ps) [] X A.

Definition steps env E := forall f r d t, admit f env r = Accept (d::env) ->
  read_plain d = Some t -> SelectorLocal.obligation E t.

Lemma scope ps e n X : read ps n e = Some X -> scoped n e = true.
Proof.
  revert n X. induction e; intros k x h; cbn [read] in h; cbn [scoped];
    try discriminate; try reflexivity.
  { destruct (n <? k); [reflexivity|discriminate]. }
  all: destruct (read ps k e1) as [u|] eqn:p; [|discriminate];
    match type of h with context [read _ ?d ?child] =>
      destruct (read ps d child) as [v|] eqn:q; [|discriminate] end;
    now rewrite (IHe1 _ _ p),(IHe2 _ _ q).
Qed.

Fixpoint depth n := match n with
  | NameAnon => 0 | NameNum a _ | NameStr a _ => S (depth a) end.
Fixpoint number k := match k with
  | 0 => NameAnon | S j => NameNum (number j) 0%N end.

Lemma fresh env : exists n, find_decl n env = None /\ name_mem n reserved_names = false.
Proof.
  assert (large : forall ds, exists k, forall n, k <= depth n -> find_decl n ds = None).
  { induction ds as [|d ds [k ih]].
    - exists 0. reflexivity.
    - exists (k + S (depth (decl_name d))). intros n h. cbn [find_decl].
      destruct (name_eqb n (decl_name d)) eqn:test.
      + apply name_eqb_eq in test. subst n. lia.
      + apply ih. lia. }
  destruct (large env) as [k big].
  assert (size : depth (number k) = k) by (clear big; induction k; cbn; congruence).
  exists (number (S k)). split; [apply big; cbn; lia|reflexivity].
Qed.

Lemma test f env n ps a A : read ps 0 a = Some A -> find_decl n env = None ->
  (check_header f env n ps a = Accept tt <-> passes f env ps a).
Proof.
  intros r new. unfold check_header,passes. rewrite new,(scope r).
  destruct (names_unique ps); cbn [negb].
  2: { split; [discriminate|intros [bad _];discriminate]. }
  split.
  - intro ok. apply accepted_bind in ok as (t&inf&ok).
    apply accepted_bind in ok as (y&wh&ok). destruct y; try discriminate.
    split; [reflexivity|]. eauto.
  - intros (_&t&u&inf&wh). rewrite inf. cbn [Syntax.bind]. now rewrite wh.
Qed.

Lemma necessary env E : steps env E -> headers env E /\ bodies env E.
Proof.
  intro law. destruct (fresh env) as [n [new allowed]]. split.
  - intros f ps a A read_a ok.
    pose proof (proj2 (@test f env n ps a A read_a new) ok) as head.
    assert (go : admit f env (InputAxiom n ps a false) =
      Accept (entry assumption n ps a a :: env)).
    { cbn [admit]. rewrite allowed. unfold checked_constant. now rewrite head. }
    assert (row : read_plain (entry assumption n ps a a) =
      Some (VDAxiom (Build_VConstVal (Build_VConstant (length ps) A) n))).
    { unfold read_plain, signature. cbn [entry decl_params decl_type]. now rewrite read_a. }
    exact (proj1 (law _ _ _ _ go row)).
  - intros f ps a A x X read_a ok read_x check_x.
    pose proof (proj2 (@test f env n ps a A read_a new) ok) as head.
    assert (go : admit f env (InputOpaque n ps a x false) =
      Accept (entry opaque n ps a x :: env)).
    { cbn [admit]. rewrite allowed. unfold checked_constant.
      now rewrite head,(scope read_x),check_x. }
    assert (row : read_plain (entry opaque n ps a x) =
      Some (VDOpaque (semantic n (length ps) A X))).
    { unfold read_plain, signature. cbn [entry decl_params decl_type decl_kind_of decl_value].
      now rewrite read_a,read_x. }
    exact (law _ _ _ _ go row).
Qed.

Theorem exact env E : VEnvWF E ->
  (steps env E <-> headers env E /\ bodies env E).
Proof.
  intro wf. split; [apply necessary|].
  intros [heads values] f r d t go. destruct (OracleStep.checks go) as [head body].
  unfold read_plain, signature.
  destruct (read (decl_params d) 0 (decl_type d)) as [A|] eqn:a; [|discriminate].
  pose proof (proj1 (@test f env _ _ _ _ a (header_fresh head)) head) as ok.
  destruct (decl_kind_of d), (decl_value d) as [e|]; try discriminate.
  { injection 1 as <-. destruct (heads _ _ _ _ a ok) as [u type].
    split; [exists u; exact type|].
    exact (proj1 (VIsDefEq_closedN (VEnvWF_closed wf) type I)). }
  all: destruct (read (decl_params d) 0 e) as [x|] eqn:b; [|discriminate];
    injection 1 as <-; exact (values _ _ _ _ _ _ a ok b (body _ eq_refl)).
Qed.

Theorem criterion : Gap.preserves <->
  forall env tr E, Origin.reachable env -> certified env tr E -> headers env E /\ bodies env E.
Proof.
  rewrite Batch.exact. split.
  - intros law env tr E path certified. apply necessary.
    intros f r d t. exact (law f env tr E r d t path certified).
  - intros all f env tr E r d t path st.
    exact (proj2 (@exact env E (VEnvDeclsWF_to_VEnvWF (history st)))
      (all _ _ _ path st) f r d t).
Qed.

From Reach Require Probe Read Positive Separate Header.

Theorem both_fail :
  ~headers Probe.base Positive.model /\ ~bodies Probe.base Positive.model.
Proof.
  split.
  - intro law. apply Header.invalid.
    eapply (@law 12 [] Header.type1 Header.ty); [reflexivity|].
    split; [reflexivity|]. eexists. eexists. split; reflexivity.
  - intro law. apply Separate.impossible.
    eapply (@law 12 [] Probe.target1 Read.target Probe.value1 Read.value);
      try reflexivity.
    split; [reflexivity|]. eexists. eexists. split; reflexivity.
Qed.

Print Assumptions scope.
Print Assumptions fresh.
Print Assumptions test.
Print Assumptions necessary.
Print Assumptions exact.
Print Assumptions criterion.
Print Assumptions both_fail.
