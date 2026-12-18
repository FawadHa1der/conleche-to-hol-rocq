(** Restrict constant erasure to a finite table fixed before searching
    for a derivation. Hidden steps may instantiate the constant at extra
    levels. We put those variables at the oldest end of the telescope
    and remove them by the inverse weakening theorem. *)
From Joint Require Export StratVisible StrengthReps StrengthSlot.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition erase_at c M (G : list VExpr) x := erase_c c (slot M) (length G) x.
Definition erase_at_ctx c ci M G := erase_c_ctx c (slot M) G ++ ac_cbot ci M.

Lemma erase_at_bound {c ci M G x} :
  vclosedN (length G) x -> incl (expr_c_levels c x) M ->
  vclosedN (length (erase_at_ctx c ci M G)) (erase_at c M G x).
Proof.
  intros cl inside. unfold erase_at_ctx, ac_cbot.
  rewrite length_app, erase_c_ctx_length, length_map.
  apply erase_closed; [exact cl|]. intros ls h. exact (slot_bound (inside _ h)).
Qed.

Lemma erase_at_ctx_closed {c ci M G} :
  VCtxClosed G -> VCtxClosed (ac_cbot ci M) -> incl (ctx_c_levels c G) M ->
  VCtxClosed (erase_at_ctx c ci M G).
Proof.
  intros cg cb inside. apply erase_ctx_closed; [exact cg|exact cb|].
  intros ls h. unfold ac_cbot. rewrite length_map. exact (slot_bound (inside _ h)).
Qed.

Section Fresh.
Context {E : VEnv} {c : name} {ci : VConstant} {F : VEnv}
  (wf : VEnvWF E) (inj : DefEqInjectivity E)
  (ct : VConstantWF E ci) (add : venv_add_const E c ci = Some F).

Theorem erase_forward {U G x y M} :
  VCtxWF F U G -> ac_verts_valid ci U M ->
  incl (ctx_c_levels c G) M -> incl (expr_c_levels c x) M -> incl (expr_c_levels c y) M ->
  VIsDefEqU F U G x y ->
  VCtxWF E U (erase_at_ctx c ci M G) /\
  VIsDefEqU E U (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y).
Proof.
  intros wg ok ig ix iy [T eq].
  destruct (@ac_forward_ctx_exists E c ci F wf ct add U G wg)
    as [g [vg [_ g_ok]]].
  destruct (@ac_forward_exists E c ci F wf ct add U G _ _ _ eq)
    as [e [ve [_ [_ [_ d_ok]]]]].
  set (L := g ++ e). set (D := edge_endpoints L). set (V := M ++ D).
  set (H := L ++ repEdges V).
  assert (gi : incl g H) by (apply incl_appl, incl_appl, incl_refl).
  assert (ei : incl e H) by (apply incl_appl, incl_appr, incl_refl).
  assert (cover : incl (edge_endpoints L) V) by (apply incl_appr, incl_refl).
  pose proof (ac_edges_valid_app vg ve) as valid.
  pose proof (visible_app ok (ac_verts_valid_endpoints valid)) as vertices.
  pose proof (ac_edges_valid_app valid (repEdges_valid vertices)) as hv.
  assert (full : incl (edge_endpoints H) V).
  { unfold H. rewrite edge_endpoints_app. apply incl_app; [exact cover|apply repEdges_incl]. }
  pose proof (g_ok H V gi hv vertices (edge_coverage full)) as big.
  pose proof (d_ok H V ei hv vertices (edge_coverage full)) as step.
  assert (same : forall ls, In ls M -> ac_idx H V ls = slot M ls).
  { intros ls h. rewrite (slot_ideq h).
    exact (@ac_idx_stable ci U L M D valid vertices cover ls h). }
  pose proof (@erase_ctx_same c (ac_idx H V) (slot M) G (fun l h => same l (ig l h))) as ctx.
  assert (shift : erase_c_ctx c (ac_idx H V) G ++ ac_cbot ci V =
                  erase_at_ctx c ci M G ++ ac_cbot ci D).
  { rewrite ctx. unfold erase_at_ctx, ac_cbot, V. now rewrite map_app, app_assoc. }
  cbv zeta in big, step. rewrite shift in big, step.
  rewrite (@erase_same c (ac_idx H V) (slot M) _ x (fun l h => same l (ix l h))),
          (@erase_same c (ac_idx H V) (slot M) _ y (fun l h => same l (iy l h))) in step.
  pose proof (VEnvWF_closed (@ac_wf1 E c ci F wf ct add)) as cl.
  pose proof (VCtxWF_closed cl wg) as cg.
  pose proof (VCtxWF_closed (VEnvWF_closed wf) (@ac_cbot_wf E ci wf ct U M ok)) as cb.
  pose proof (oldest_lift (ac_cbot ci D) (erase_at_ctx_closed cg cb ig)) as w.
  split; [exact (VCtxWF_weakN_inv wf inj w big)|].
  apply (proj1 (defeq_weakN_iff inj big w)).
  destruct (VIsDefEq_closedN cl eq cg) as [cx [cy _]].
  rewrite (@vclosedN_vliftN_eq _ _ _ (erase_at_bound (ci:=ci) cx ix)),
          (@vclosedN_vliftN_eq _ _ _ (erase_at_bound (ci:=ci) cy iy)).
  eexists. exact step.
Qed.

Theorem erase_backward {U G x y M} :
  VCtxWF F U G -> VExprWF F U G x -> VExprWF F U G y ->
  ac_verts_valid ci U M ->
  incl (ctx_c_levels c G) M -> incl (expr_c_levels c x) M -> incl (expr_c_levels c y) M ->
  VCtxWF E U (erase_at_ctx c ci M G) ->
  VIsDefEqU E U (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y) ->
  VIsDefEqU F U G x y.
Proof.
  intros wg [A tx] [B ty] ok ig ix iy we [T eq].
  pose proof (@ac_wf1 E c ci F wf ct add) as wff.
  pose proof (VEnvWF_closed wff) as cl.
  pose proof (VCtxWF_closed cl wg) as cg.
  pose proof (VCtxWF_levelWF wff wg) as lg.
  unfold erase_at_ctx, erase_at in we, eq.
  rewrite (@erase_ctx_same c (slot M) (ideq M) G (fun l h => slot_ideq (ig l h))) in we, eq.
  rewrite (@erase_same c (slot M) (ideq M) _ x (fun l h => slot_ideq (ix l h))),
          (@erase_same c (slot M) (ideq M) _ y (fun l h => slot_ideq (iy l h))) in eq.
  eexists. exact (@ac_lift_back E c ci F wf ct add U (repEdges M) M G x y T
    (repEdges_valid ok) ok (edge_coverage (@repEdges_incl M)) wg we ig
    (proj1 (VIsDefEq_closedN cl tx cg)) (proj1 (VIsDefEq_levelWF tx lg)) ix
    (proj1 (VIsDefEq_closedN cl ty cg)) (proj1 (VIsDefEq_levelWF ty lg)) iy eq).
Qed.

Theorem erase_convert {U G x y} :
  VCtxWF F U G -> VExprWF F U G x -> VExprWF F U G y ->
  let M := visible c G x y in let D := erase_at_ctx c ci M G in
  let p := erase_at c M G x in let q := erase_at c M G y in
  VCtxWF E U D /\ VExprWF E U D p /\ VExprWF E U D q /\
  (VIsDefEqU E U D p q <-> VIsDefEqU F U G x y).
Proof.
  intros wg tx ty M D p q.
  pose proof (visible_valid wf ct add wg tx ty) as ok.
  destruct (visible_spec c G x y) as [ig [ix iy]].
  destruct (erase_forward wg ok ig ix ix tx) as [we tp].
  destruct (erase_forward wg ok ig iy iy ty) as [_ tq].
  exact (conj we (conj tp (conj tq (conj
    (erase_backward wg tx ty ok ig ix iy we)
    (fun eq => proj2 (erase_forward wg ok ig ix iy eq)))))).
Qed.
End Fresh.

Print Assumptions erase_forward.
Print Assumptions erase_backward.
Print Assumptions erase_convert.
