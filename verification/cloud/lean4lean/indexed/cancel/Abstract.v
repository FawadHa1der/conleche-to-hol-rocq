(** Extending the signature by one fresh, possibly universe-polymorphic
    constant preserves each sorted head property independently. In
    particular the predecessor need not satisfy inverse weakening.

    Use LeanPort's finite abstraction of the instances of a constant.
    Edges record universe comparisons used in a particular derivation.
    Replacing occurrences by variables at representatives gives a
    judgment in the preceding theory. After inverting the head there,
    each component judgment lives at a sort. Substitution fixes that
    sort literally, so no uniqueness or depth hypothesis is needed
    while translating back. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence InjectivityPreservation.
From Joint Require Import StratChain StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Abstract.
Context {A E : VEnv} {c : name} {ci : VConstant}
        (wf : VEnvWF A) (ty : VConstantWF A ci) (add : venv_add_const A c ci = Some E).

Lemma abstract_eq U G x y T : VCtxWF E U G -> VIsDefEq E U G x y T ->
  exists edges vertices,
    let idx := ac_idx edges vertices in
    let H := erase_c_ctx c idx G ++ ac_cbot ci vertices in
    ac_edges_valid ci U edges /\ ac_verts_valid ci U vertices /\
    (forall a b, In (a,b) edges -> In a vertices /\ In b vertices) /\
    incl (ctx_c_levels c G) vertices /\
    incl (expr_c_levels c x) vertices /\ incl (expr_c_levels c y) vertices /\
    VCtxWF A U H /\
    VIsDefEq A U H (erase_c c idx (length G) x) (erase_c c idx (length G) y)
      (erase_c c idx (length G) T).
Proof.
  intros wg eq.
  destruct (ac_forward_ctx_exists wf ty add wg) as (g&vg&ig&cg).
  destruct (ac_forward_exists wf ty add eq) as (d&vd&ix&iy&_&cd).
  set (edges := g ++ d). set (vs := edge_endpoints edges).
  assert (vgd : ac_edges_valid ci U edges) by exact (ac_edges_valid_app vg vd).
  pose proof (ac_verts_valid_endpoints vgd) as vv.
  assert (cover : forall a b, In (a,b) edges -> In a vs /\ In b vs).
  { intros a b e. exact (edge_endpoints_in e). }
  assert (lg : incl g edges) by exact (incl_appl _ (incl_refl _)).
  assert (ld : incl d edges) by exact (incl_appr _ (incl_refl _)).
  assert (ctx : incl (ctx_c_levels c G) vs).
  { intros i m. exact (edge_endpoints_incl lg (ig i m)). }
  assert (both : incl (edge_endpoints d ++ ctx_c_levels c G) vs).
  { apply incl_app; [exact (edge_endpoints_incl ld)|exact ctx]. }
  exists edges,vs. exact (conj vgd (conj vv (conj cover (conj ctx
    (conj (incl_tran ix both) (conj (incl_tran iy both)
      (conj (cg edges vs lg vgd vv cover) (cd edges vs ld vgd vv cover)))))))).
Qed.

Theorem add_sorts : SortedSortInjectivity A -> SortedSortInjectivity E.
Proof.
  intros old U G u v wg [s eq].
  destruct (abstract_eq wg eq) as (d&vs&_&_&_&_&_&_&wh&h).
  exact (old U _ u v wh (ex_intro _ s h)).
Qed.

Theorem add_apart : SortedHeadDisjoint A -> SortedHeadDisjoint E.
Proof.
  intros old U G u X Y wg [s eq].
  destruct (abstract_eq wg eq) as (d&vs&_&_&_&_&_&_&wh&h).
  exact (old U _ u (erase_c c (ac_idx d vs) (length G) X)
    (erase_c c (ac_idx d vs) (S (length G)) Y) wh (ex_intro _ s h)).
Qed.

Theorem add_products : SortedPiCancellation A -> SortedPiCancellation E.
Proof.
  intros old U G X Y P Q wg [s eq].
  destruct (abstract_eq wg eq) as (d&vs&vd&vv&cover&ig&il&ir&wh&h).
  cbn [erase_c] in h.
  destruct (old U _ _ _ _ _ wh (ex_intro _ s h)) as [[u dom] [v cod]].
  cbn [expr_c_levels] in il,ir.
  apply incl_app_inv in il as [ix iy]. apply incl_app_inv in ir as [ip iq].
  pose proof (@VEnvWF_add_const A c ci E wf ty add) as we.
  pose proof (VEnvWF_closed we) as cl.
  destruct (VIsDefEq_closedN cl eq (VCtxWF_closed cl wg)) as [[cx cy] [[cp cq] _]].
  destruct (VIsDefEq_levelWF eq (VCtxWF_levelWF we wg)) as [[lx ly] [[lp lq] _]].
  pose proof (ac_lift_back wf ty add vd vv cover wg wh ig cx lx ix cp lp ip dom) as a.
  assert (wx : VCtxWF E U (X::G)).
  { exact (strat_cons wg (VIsDefEq_refl_l a)). }
  assert (igx : incl (ctx_c_levels c (X::G)) vs).
  { unfold ctx_c_levels. cbn. now apply incl_app. }
  pose proof (strat_cons wh (VIsDefEq_refl_l dom)) as whx.
  pose proof (ac_lift_back wf ty add vd vv cover wx whx igx cy ly iy cq lq iq cod) as b.
  exact (conj (ex_intro _ u a) (ex_intro _ v b)).
Qed.
End Abstract.

Print Assumptions abstract_eq.
Print Assumptions add_sorts.
Print Assumptions add_apart.
Print Assumptions add_products.
