(** Exact erasure on untrusted terms. Before replacing a constant by a
    variable we check the old variable bounds, because an out-of-scope
    index could otherwise denote one of the newly inserted variables.
    Level lists and the arity at each visible instance are checked too. *)
From Joint Require Export StratErase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ScopeCheck U G x y :=
  VCtxClosed G /\ VCtxLevelWF U G /\
  vclosedN (length G) x /\ vlevelWF U x /\
  vclosedN (length G) y /\ vlevelWF U y.

Lemma scope_of_eq {E U G x y} :
  VEnvWF E -> VCtxWF E U G -> VIsDefEqU E U G x y -> ScopeCheck U G x y.
Proof.
  intros wf wg [T eq].
  pose proof (VEnvWF_closed wf) as cl.
  pose proof (VCtxWF_closed cl wg) as cg.
  pose proof (VCtxWF_levelWF wf wg) as lg.
  destruct (VIsDefEq_closedN cl eq cg) as [cx [cy _]].
  destruct (VIsDefEq_levelWF eq lg) as [lx [ly _]].
  unfold ScopeCheck. tauto.
Qed.

Section Fresh.
Context {E : VEnv} {c : name} {ci : VConstant} {F : VEnv}
  (wf : VEnvWF E) (inj : DefEqInjectivity E)
  (ct : VConstantWF E ci) (add : venv_add_const E c ci = Some F).

Lemma erase_raw_ctx {U G M} :
  VCtxClosed G -> VCtxLevelWF U G -> ac_verts_valid ci U M ->
  incl (ctx_c_levels c G) M ->
  VCtxWF E U (erase_c_ctx c (ideq M) G ++ ac_cbot ci M) ->
  VCtxWF F U G.
Proof.
  induction G as [|A G ih]; [intros;exact I|].
  intros [cg ca] [lg la] valid sub [we [u ta]].
  unfold ctx_c_levels in sub. cbn in sub.
  apply incl_app_inv in sub as [ia ig].
  pose proof (ih cg lg valid ig we) as wg.
  split; [exact wg|]. exists u.
  exact (@ac_lift_back E c ci F wf ct add U (repEdges M) M G A A (VSort u)
    (repEdges_valid valid) valid (edge_coverage (@repEdges_incl M)) wg we ig
    ca la ia ca la ia ta).
Qed.

Theorem erase_raw_convert {U G x y} :
  let M := visible c G x y in let D := erase_at_ctx c ci M G in
  let p := erase_at c M G x in let q := erase_at c M G y in
  ((ScopeCheck U G x y /\ ac_verts_valid ci U M) /\
   VCtxWF E U D /\ VIsDefEqU E U D p q <->
   VCtxWF F U G /\ VIsDefEqU F U G x y).
Proof.
  intros M D p q. destruct (visible_spec c G x y) as [ig [ix iy]].
  split.
  - intros [[[cg [lg [cx [lx [cy ly]]]]] valid] [we [T eq]]].
    unfold D, p, q, erase_at_ctx, erase_at in we, eq.
    rewrite (@erase_ctx_same c (slot M) (ideq M) G (fun l h => slot_ideq (ig l h))) in we, eq.
    rewrite (@erase_same c (slot M) (ideq M) _ x (fun l h => slot_ideq (ix l h))),
            (@erase_same c (slot M) (ideq M) _ y (fun l h => slot_ideq (iy l h))) in eq.
    pose proof (erase_raw_ctx cg lg valid ig we) as wg.
    split; [exact wg|]. eexists.
    exact (@ac_lift_back E c ci F wf ct add U (repEdges M) M G x y T
      (repEdges_valid valid) valid (edge_coverage (@repEdges_incl M)) wg we ig
      cx lx ix cy ly iy eq).
  - intros [wg [T eq]].
    pose proof (visible_valid wf ct add wg (ex_intro _ T (VIsDefEq_refl_l eq))
      (ex_intro _ T (VIsDefEq_refl_r eq))) as ok.
    split.
    + exact (conj (scope_of_eq (@ac_wf1 E c ci F wf ct add) wg (ex_intro _ T eq)) ok).
    + exact (erase_forward wf inj ct add wg ok ig ix iy (ex_intro _ T eq)).
Qed.
End Fresh.

Print Assumptions scope_of_eq.
Print Assumptions erase_raw_ctx.
Print Assumptions erase_raw_convert.
