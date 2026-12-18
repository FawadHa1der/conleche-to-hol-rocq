(** Preservation of product cancellation through pure declarations
    without the inverse weakening field. The pinned port provides
    forward maps and retraction lemmas for each individual declaration.
    At a constant we use just two edge sets, for the context and for the
    product equation. Inverting that equation supplies the extra context
    needed to use the retraction under the binder. *)
From LeanPort Require Import PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Pullback PullFields StratChain StratReduction
  DepthForcesSorts SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma sorted_from_fields E : SortFields E -> SortedSortInjectivity E.
Proof.
  intros [sort _] U G u v wg [s h]. exact (sort _ _ _ _ wg (ex_intro _ _ h)).
Qed.

Section Delta.
Context {E : VEnv} {dv : VDefVal} {M : VEnv} (wf : VEnvWF E)
        (typed : VDefValWF E dv)
        (add : venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some M)
        (sf : SortFields E) (pi : SortedPiCancellation E).
Let F := venv_add_defeq M (vdef_to_defeq dv).
Let unfold_d := vunfold_const (vdv_name dv) (vdv_value dv).

Lemma reflect_unfold {U G x y} :
  VCtxWF F U G -> VIsType F U G x -> VIsType F U G y ->
  SortedEq E U (map unfold_d G) (unfold_d x) (unfold_d y) ->
  SortedEq F U G x y.
Proof.
  intros wg [u tx] [v ty] [w h].
  pose proof (ad_forward_ctx wf typed add wg) as old.
  pose proof (ad_forward wf typed add tx) as xt.
  pose proof (ad_forward wf typed add ty) as yt.
  pose proof (strat_retype wf (sorted_from_fields sf) pi old xt h) as aligned.
  pose proof (strat_unique wf (sorted_from_fields sf) pi old yt
                (VIsDefEq_refl_r aligned)) as sorts.
  pose proof (@sorted_from_fields E sf U _ v u old sorts) as same.
  pose proof (ad_hasType_unf wf typed add wg ty) as right.
  pose proof (ad_wf2 wf typed add) as wff.
  exists u. eapply VDF_trans; [exact (ad_hasType_unf wf typed add wg tx)|].
  eapply VDF_trans; [exact (ad_lift_back wf typed add wg aligned)|].
  exact (VDF_symm (VDF_defeqDF (@VDF_sortDF F U G v u
          (VIsDefEq_sort_r wff wg ty) (VIsDefEq_sort_r wff wg tx) same) right)).
Qed.

Theorem pure_pi_definition : SortedPiCancellation F.
Proof.
  intros U G A B C D wg [s h].
  pose proof (ad_wf2 wf typed add) as wff.
  destruct (VHasType_forallE_inv wff (VIsDefEq_refl_l h)) as [ta tb].
  destruct (VHasType_forallE_inv wff (VIsDefEq_refl_r h)) as [tc [u td]].
  pose proof (ad_forward_ctx wf typed add wg) as old.
  pose proof (ad_forward wf typed add h) as converted.
  destruct (@pi U _ (unfold_d A) (unfold_d B) (unfold_d C) (unfold_d D) old
             (ex_intro (fun v => VIsDefEq E U _ _ _ (VSort v)) s converted))
    as [dom fib].
  pose proof (reflect_unfold wg ta tc dom) as reflected.
  split; [exact reflected|].
  destruct reflected as [v a].
  pose proof (VIsDefEq_defeqDF_l (VEnvWF_closed wff) (VDF_symm a) td) as moved.
  exact (@reflect_unfold U (A :: G) _ _ (conj wg ta) tb
    (ex_intro (fun w => VHasType F U (A :: G) D (VSort w)) u moved) fib).
Qed.
End Delta.

Section Fresh.
Context {E : VEnv} {c : name} {ci : VConstant} {F : VEnv} (wf : VEnvWF E)
        (typed : VConstantWF E ci) (add : venv_add_const E c ci = Some F)
        (pi : SortedPiCancellation E).

Theorem pure_pi_constant : SortedPiCancellation F.
Proof.
  intros U G A B C D wg [s h].
  pose proof (@ac_wf1 E c ci F wf typed add) as wff.
  destruct (@ac_forward_ctx_exists E c ci F wf typed add U G wg)
    as [g [vg [ig g_ok]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G _ _ _ h)
    as [e [ve [left [right [_ d_ok]]]]].
  set (edges := g ++ e).
  set (verts := edge_endpoints edges).
  assert (gi : incl g edges) by (apply incl_appl; apply incl_refl).
  assert (ei : incl e edges) by (apply incl_appr; apply incl_refl).
  pose proof (ac_edges_valid_app vg ve) as valid.
  pose proof (ac_verts_valid_endpoints valid) as vertices.
  pose proof (@edge_endpoints_in edges) as covers.
  pose proof (g_ok edges verts gi valid vertices covers) as ctx.
  pose proof (d_ok edges verts ei valid vertices covers) as eq.
  pose proof (incl_tran ig (edge_endpoints_incl gi)) as ig'.
  assert (inside : incl (edge_endpoints e ++ ctx_c_levels c G) verts).
  { apply incl_app; [exact (edge_endpoints_incl ei)|exact ig']. }
  destruct (incl_app_inv (expr_c_levels c A) (expr_c_levels c B) (incl_tran left inside)) as [ia ib].
  destruct (incl_app_inv (expr_c_levels c C) (expr_c_levels c D) (incl_tran right inside)) as [ic id'].
  pose proof (VEnvWF_closed wff) as closed.
  destruct (VIsDefEq_closedN closed h (VCtxWF_closed closed wg))
    as [[ca cb] [[cc cd] _]].
  destruct (VIsDefEq_levelWF h (VCtxWF_levelWF wff wg))
    as [[la lb] [[lc ld] _]].
  cbn [erase_c] in eq.
  destruct (@pi U _ _ _ _ _ ctx
              (ex_intro (fun v => VIsDefEq E U _ _ _ (VSort v)) s eq))
    as [[u dom] [v fib]].
  split.
  - exists u. exact (@ac_lift_back E c ci F wf typed add U edges verts G A C (VSort u)
                      valid vertices covers wg ctx ig' ca la ia cc lc ic dom).
  - exists v. pose proof (proj1 (VHasType_forallE_inv wff (VIsDefEq_refl_l h))) as ta.
    refine (@ac_lift_back E c ci F wf typed add U edges verts (A :: G) B D (VSort v)
             valid vertices covers (conj wg ta) _ _ cb lb ib cd ld id' fib).
    + split; [exact ctx|]. exists u. exact (VIsDefEq_refl_l dom).
    + unfold ctx_c_levels. cbn. apply incl_app; [exact ia|exact ig'].
Qed.
End Fresh.

Theorem pure_pi_sorted E : VEnvPureWF E -> SortedPiCancellation E.
Proof.
  induction 1 as [|E c ci F p ih wt add|E dv M p ih wt add].
  - exact empty_sorted_pi.
  - exact (@pure_pi_constant _ _ _ _ (VEnvPureWF_wf p) wt add ih).
  - exact (@pure_pi_definition _ _ _ (VEnvPureWF_wf p) wt add (pure_sort_fields p) ih).
Qed.

Theorem pure_pi_depth E : VEnvPureWF E -> DepthPiField E.
Proof.
  intro p. exact (@strat_pi_inversion E (VEnvPureWF_wf p)
     (sorted_from_fields (pure_sort_fields p)) (pure_pi_sorted p)).
Qed.

Theorem pure_unique {E U G e A B} :
  VEnvPureWF E -> VCtxWF E U G -> VHasType E U G e A ->
  VHasType E U G e B -> SortedEq E U G A B.
Proof.
  intro p. exact (@strat_unique E U G e A B (VEnvPureWF_wf p)
     (sorted_from_fields (pure_sort_fields p)) (pure_pi_sorted p)).
Qed.

Print Assumptions reflect_unfold.
Print Assumptions pure_pi_definition.
Print Assumptions pure_pi_constant.
Print Assumptions pure_pi_sorted.
Print Assumptions pure_pi_depth.
Print Assumptions pure_unique.
