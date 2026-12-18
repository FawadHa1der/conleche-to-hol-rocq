(** A generic cache hit for a shared, closed argument type. The caller
    supplies ordinary tree syntax only. Both the hash-consed identifier
    and both local context IDs are obtained from the pinned operations
    starting with empty tables. *)
From Stdlib Require Import List PArith.BinPos FSets.FMapPositive.
From LeanPort Require Import Syntax Checker EagerPolicy FuelConfig CachedChecker VerifyExpr
  VerifyCachedCore DagScope.
From Joint Require Import EquationsDecision EquationsBatch EquationsOrdinary EquationsTower.
Import ListNotations Batch Ordinary.
Set Implicit Arguments.
Unset Strict Implicit.

Module Sharing.
Definition kernel :=
  c_checker (fun x => find_decl x []) (uniform_fuel_config 2) []
    (core_nat_ready []) (core_string_ready []) (core_bool_ready []) [].
Definition cachedCall := c_of_expr false false Call.
Definition arr e := mk_cpi NameAnon BDefault e e.

Definition checkOpen p : result expr :=
  let '(ce, _, hc) := hc_intern (c_of_expr false false p) empty_hc_store in
  let act :=
    g <-- c_push_binding empty_c_context (arr ce) None ;;
    g <-- c_push_binding g ce None ;;
    cm_infer kernel g cachedCall in
  bind (fst (act (initial_checker_state hc))) (fun t => Accept (c_erase t)).

Definition fresh st :=
  cs_infer_chk_cache st = PositiveMap.empty _.

Lemma tagged {e i} : ce_dag e = Some i -> forall hc, hc_intern e hc = (e,i,hc).
Proof.
  intros tag hc. destruct e; cbn [hc_intern]; now rewrite tag.
Qed.

Lemma tagged_arr {e i} : ce_dag e = Some i -> forall hc,
  exists j hc', hc_intern (arr e) hc = (c_tag_dag j (arr e),j,hc').
Proof.
  intros tag hc. unfold arr, mk_cpi. cbn [hc_intern ce_dag c_meta mk_cmeta cm_dag].
  rewrite (tagged tag), (tagged tag). unfold hc_mk_pi_ids.
  destruct (pmap2_find _ _ _); eexists; eexists; reflexivity.
Qed.

Lemma push_run {g t st tt i hc} :
  fresh st -> hc_intern t (cs_hc st) = (tt,i,hc) ->
  exists g' st',
    c_push_binding g t None st = (Accept g', st') /\
    cc_bound g' = {| cb_type := tt; cb_value := None |} :: cc_bound g /\ fresh st'.
Proof.
  intros fr hin. unfold c_push_binding. rewrite hin.
  destruct (c_ctx_trie_find _ _ _); eexists; eexists; repeat split; exact fr.
Qed.

Lemma cached_body {g st e i j} :
  fresh st -> ce_lbr e = 0 -> ce_dag e = Some i ->
  cc_bound g =
    [{| cb_type := e; cb_value := None |};
     {| cb_type := c_tag_dag j (arr e); cb_value := None |}] ->
  fst (cm_infer kernel g cachedCall st) = Accept e.
Proof.
  intros fr dep tag bound.
  unfold kernel, c_checker, cachedCall. cbn [c_of_expr].
  change (fst (c_infer_step (fun x => find_decl x []) [] false false
    (c_checker_mode (fun x => find_decl x []) (uniform_fuel_config 2) [] false false false NormalReduction 1 [])
    1 [] true g (mk_capp (mk_cbvar 1) (mk_cbvar 0)) st) = Accept e).
  cbn [mk_capp mk_cbvar c_infer_step c_should_cache_infer negb].
  destruct (hc_intern _ _) as [[u id] hc].
  unfold c_infer_find, pmap2_find. cbn [st_set_hc cs_infer_chk_cache].
  rewrite fr, PositiveMap.gempty. unfold c_bind. rewrite bound.
  assert (lbr : ce_lbr (c_tag_dag j (arr e)) = 0).
  { rewrite ce_lbr_tag_dag. change (Nat.max (ce_lbr e) (Nat.pred (ce_lbr e)) = 0). now rewrite dep. }
  cbn [nth_error cb_type]. unfold c_id_op, cm_lift_id. rewrite lbr, dep.
  assert (pi : forall st0, cm_whnf (c_checker_mode (fun x => find_decl x []) (uniform_fuel_config 2) [] false false false NormalReduction 1 []) g (c_tag_dag j (arr e)) st0 = (Accept (c_tag_dag j (arr e)), st0)) by reflexivity.
  cbn [Nat.leb]. rewrite pi.
  cbn [arr mk_cpi c_tag_dag].
  assert (same : forall st0, cm_app_type_defeq (c_checker_mode (fun x => find_decl x []) (uniform_fuel_config 2) [] false false false NormalReduction 1 []) g (mk_cbvar 0) e e st0 = (Accept true, st_set_hc (cs_hc st0) st0)).
  { intro st0. unfold cm_app_type_defeq. replace (c_is_eager_reduce_argument (mk_cbvar 0)) with false by reflexivity. cbn [c_checker_mode cm_defeq].
    unfold c_defeq_step. rewrite (tagged tag), (tagged tag), Pos.eqb_refl. reflexivity. }
  rewrite same. cbn [c_pure require]. unfold cm_instantiate_id, cm_subst_id. rewrite dep. reflexivity.
Qed.

Lemma shared_run {e i hc} :
  ce_lbr e = 0 -> ce_dag e = Some i ->
  fst ((g <-- c_push_binding empty_c_context (arr e) None ;;
        g <-- c_push_binding g e None ;;
        cm_infer kernel g cachedCall) (initial_checker_state hc)) = Accept e.
Proof.
  intros dep tag. destruct (tagged_arr tag hc) as [j [hc1 hj]].
  destruct (@push_run empty_c_context (arr e) (initial_checker_state hc) _ _ _
    eq_refl hj) as [g [st [run [bound fresh1]]]].
  destruct (@push_run g e st _ _ _ fresh1 (tagged tag (cs_hc st))) as
    [g' [st' [run' [bound' fresh2]]]].
  unfold c_bind. rewrite run, run'. rewrite bound in bound'.
  exact (cached_body fresh2 dep tag bound').
Qed.

Theorem checkOpen_correct p : scoped 0 p = true ->
  exists t, checkOpen p = Accept t /\ expr_eqb t p = true.
Proof.
  intro closed. rewrite scoped_required_depth in closed. apply Nat.leb_le in closed.
  destruct (c_of_expr_wf false false (fun _ => None) p) as [wf erased].
  pose proof (hc_intern_sound hc_wf_empty wf) as sound.
  unfold checkOpen. destruct (hc_intern _ _) as [[e i] hc].
  destruct sound as [a [x [_ [_ [_ [tag [eq [_ wf']]]]]]]].
  rewrite erased in eq. pose proof (c_lbr_wf_eq (proj1 wf')) as d.
  rewrite (expr_eqb_required_depth eq) in d.
  assert (dep : ce_lbr e = 0) by (unfold ce_lbr; lia).
  rewrite (@shared_run e i hc dep tag). now exists (c_erase e).
Qed.

Lemma scoped_P k : scoped 0 (P k) = true.
Proof.
  unfold P. generalize (Tower.closed_term k). generalize (Tower.term k).
  intro x. unfold vclosed. generalize 0 as n. revert x.
  intros x. induction x; intro d; cbn [vclosedN render scoped]; try reflexivity.
  - apply Nat.ltb_lt.
  - intros [f a]. now rewrite (IHx1 _ f), (IHx2 _ a).
  - intros [f a]. now rewrite (IHx1 _ f), (IHx2 _ a).
  - intros [f a]. now rewrite (IHx1 _ f), (IHx2 _ a).
Qed.

End Sharing.
Print Assumptions Sharing.cached_body.
Print Assumptions Sharing.checkOpen_correct.

From Joint Require Import EquationsGap EquationsThreshold.
Import Sharing.

(** This comparison concerns open inference, after constructing the
    two-local context from one shared closed type. The context is valid
    by an independent translation proof. Checking the binder domains
    themselves is not part of either open call. *)
Theorem shared_inference_gap k :
  let h := 10+k in
  VTrCtx [] venv_empty [] (setup h) (Gap.inputs h) /\
  (exists t,
    checkOpen (P h) = Accept t /\
    expr_eqb t (P h) = true /\
    VTrTyping [] venv_empty [] (Gap.inputs h) Call t Gap.call (Tower.term h)) /\
  (forall n, n <= Tower.tower h + 2 ->
    Checker.infer n [] [] (setup h) Call = Decline OutOfFuel) /\
  (forall n, Threshold.beta h + 3 <= n ->
    Checker.infer n [] [] (setup h) Call = Accept (P h)).
Proof.
  intros h. destruct (Gap.translate h) as [wg [tx [ty hty]]].
  split; [exact wg|]. split.
  - destruct (checkOpen_correct (scoped_P h)) as [t [run eq]].
    exists t. split; [exact run|]. split; [exact eq|].
    exact (conj tx (conj (VTrExpr_expr_eqb_transfer (expr_eqb_sym eq) ty) hty)).
  - exact (conj (@large_infer_lower_bound k) (proj2 (proj2 (Threshold.first_accept k)))).
Qed.

Print Assumptions shared_inference_gap.
