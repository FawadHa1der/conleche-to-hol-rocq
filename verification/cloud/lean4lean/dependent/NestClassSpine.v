(** Neutral-spine cancellation for all pure environments. A declaration
    may supply its own definitional equalities, so no confluence parameter
    is assumed. We use the empty theorem once, retracting each *argument*
    of the resulting spine through the same translation that transported
    the original equation. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import NestNeutral NestSpine StratDecSpine Injectivity
  Pullback StratChain StratCodom.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive NeutralEq (E : VEnv) (U : nat) (G : list VExpr) : VExpr -> VExpr -> Prop :=
| ne_var i : NeutralEq E U G (VBVar i) (VBVar i)
| ne_app f g x y : NeutralEq E U G f g -> VIsDefEqU E U G x y ->
    NeutralEq E U G (VApp f x) (VApp g y).

Definition SpineCancellation (E : VEnv) :=
  forall U G x y A u,
  VCtxWF E U G -> VIsDefEq E U G x y A ->
  VHasType E U G A (VSort u) -> ~ vlevel_equiv u VLZero ->
  Neutral x -> Neutral y -> NeutralEq E U G x y.

Theorem neutral_retype {E U G x y A} :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  NeutralEq E U G x y -> VHasType E U G x A -> VIsDefEq E U G x y A.
Proof.
  intros wf inj wg sp. revert A.
  induction sp as [i|f g a b fg ih ab]; intros A hx; [exact hx|].
  destruct (VHasType_app_inv wf wg hx) as [T [B [hf ha]]].
  apply (VIsDefEqU_of_l wf inj wg); [|exact hx].
  eexists. exact (VDF_appDF (ih _ hf) (VIsDefEqU_of_l wf inj wg ab ha)).
Qed.

Theorem cancel_empty : SpineCancellation venv_empty.
Proof.
  intros U G x y A u wg eq wt nz nx ny.
  pose proof (@empty_spine_inversion U G x y A u wg (VIsDefEq_refl_l eq) wt
    nz (ex_intro _ _ eq) nx ny) as sp.
  clear eq nx ny. induction sp; constructor; assumption.
Qed.

Lemma neutral_map (f : VExpr -> VExpr) :
  (forall i, f (VBVar i) = VBVar i) ->
  (forall a b, f (VApp a b) = VApp (f a) (f b)) ->
  forall x, Neutral x -> Neutral (f x).
Proof.
  intros var app x hx. induction hx; [rewrite var; constructor|].
  rewrite app. now constructor.
Qed.

(** The side condition P is chosen separately for each declaration.
    A constant needs visibility of all its universe instances, while a
    definition needs only typability of the argument in the source. *)
Lemma restore_spine {E F U G H} (f : VExpr -> VExpr) (P : VExpr -> Prop) :
  (forall i, f (VBVar i) = VBVar i) ->
  (forall a b, f (VApp a b) = VApp (f a) (f b)) ->
  (forall a b, P (VApp a b) -> P a /\ P b) ->
  (forall x y, P x -> P y -> VIsDefEqU E U H (f x) (f y) -> VIsDefEqU F U G x y) ->
  forall x y, Neutral x -> Neutral y -> P x -> P y ->
    NeutralEq E U H (f x) (f y) -> NeutralEq F U G x y.
Proof.
  intros var app split back x y nx. revert y.
  induction nx as [i|p a np ih]; intros y ny hx hy h; destruct ny as [j|q b nq];
    rewrite ?app, ?var in h; inversion h; subst.
  - constructor.
  - destruct (split _ _ hx) as [hp ha]. destruct (split _ _ hy) as [hq hb].
    apply ne_app; [now apply ih|now apply back].
Qed.

Lemma neutral_pull_disjoint {E U G x A B} :
  Pull E venv_empty -> VCtxWF E U G -> Neutral x ->
  ~ SortedEq E U G x (VForallE A B).
Proof.
  intros tr wg nx [u eq].
  destruct (tr _ _ _ _ _ wg eq) as [f [K [cf [wk h]]]].
  rewrite (cm_pi cf), (cm_sort cf) in h.
  exact (strat_neutral_disjoint_pi wk
    (@neutral_map _ (cm_bvar cf (length G)) (cm_app cf (length G)) x nx)
    (ex_intro _ _ h)).
Qed.

Lemma arg_split {E U G} :
  VEnvWF E -> VCtxWF E U G ->
  forall a b, VExprWF E U G (VApp a b) -> VExprWF E U G a /\ VExprWF E U G b.
Proof.
  intros wf wg a b [T h].
  destruct (VHasType_app_inv wf wg h) as [A [B [ha hb]]].
  exact (conj (ex_intro _ _ ha) (ex_intro _ _ hb)).
Qed.

Section Delta.
Context {E : VEnv} {dv : VDefVal} {M : VEnv}
  (wf : VEnvWF E) (inj : DefEqInjectivity E)
  (typed : VDefValWF E dv)
  (add : venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some M)
  (sp : SpineCancellation E).
Let F := venv_add_defeq M (vdef_to_defeq dv).
Let f := vunfold_const (vdv_name dv) (vdv_value dv).

Lemma restore_delta {U G} :
  VCtxWF F U G -> forall x y, VExprWF F U G x -> VExprWF F U G y ->
  VIsDefEqU E U (map f G) (f x) (f y) -> VIsDefEqU F U G x y.
Proof.
  intros wg x y [A hx] [B hy] [T eq].
  pose proof (ad_wf2 wf typed add) as wff.
  pose proof (DefEqInjectivity_add_def wf inj typed add) as ini.
  exact (VIsDefEqU_trans wff ini wg (ex_intro _ _ (ad_hasType_unf wf typed add wg hx))
    (VIsDefEqU_trans wff ini wg (ex_intro _ _ (ad_lift_back wf typed add wg eq))
      (ex_intro _ _ (VDF_symm (ad_hasType_unf wf typed add wg hy))))).
Qed.

Theorem cancel_definition : SpineCancellation F.
Proof.
  intros U G x y A u wg eq wt nz nx ny.
  pose proof (ad_forward_ctx wf typed add wg) as old.
  pose proof (@neutral_map f (fun _ => eq_refl) (fun _ _ => eq_refl)) as nmap.
  pose proof (@sp U _ _ _ _ u old (ad_forward wf typed add eq)
    (ad_forward wf typed add wt) nz (nmap x nx) (nmap y ny)) as h.
  exact (@restore_spine E F U G (map f G) f (VExprWF F U G)
    (fun _ => eq_refl) (fun _ _ => eq_refl) (arg_split (ad_wf2 wf typed add) wg)
    (restore_delta wg) x y nx ny (ex_intro _ _ (VIsDefEq_refl_l eq))
    (ex_intro _ _ (VIsDefEq_refl_r eq)) h).
Qed.
End Delta.

Print Assumptions neutral_pull_disjoint.
Print Assumptions cancel_definition.

Section Fresh.
Context {E : VEnv} {c : name} {ci : VConstant} {F : VEnv}
  (wf : VEnvWF E) (typed : VConstantWF E ci)
  (add : venv_add_const E c ci = Some F)
  (sp : SpineCancellation E).

Definition visible_typed U G verts x :=
  VExprWF F U G x /\ incl (expr_c_levels c x) verts.

Lemma visible_split {U G verts} :
  VCtxWF F U G -> forall a b, visible_typed U G verts (VApp a b) ->
    visible_typed U G verts a /\ visible_typed U G verts b.
Proof.
  intros wg a b [h sub].
  destruct (arg_split (@ac_wf1 E c ci F wf typed add) wg h) as [ha hb].
  destruct (incl_app_inv (expr_c_levels c a) (expr_c_levels c b) sub) as [ia ib].
  now split; split.
Qed.

Lemma restore_fresh {U G edges verts} :
  ac_edges_valid ci U edges -> ac_verts_valid ci U verts ->
  (forall a b, In (a,b) edges -> In a verts /\ In b verts) ->
  VCtxWF F U G -> incl (ctx_c_levels c G) verts ->
  let idx := ac_idx edges verts in
  let H := erase_c_ctx c idx G ++ ac_cbot ci verts in
  let f := erase_c c idx (length G) in
  VCtxWF E U H ->
  forall x y, visible_typed U G verts x -> visible_typed U G verts y ->
    VIsDefEqU E U H (f x) (f y) -> VIsDefEqU F U G x y.
Proof.
  intros ve vv cover wg ig idx H f old x y [[A hx] ix] [[B hy] iy] [T eq].
  pose proof (@ac_wf1 E c ci F wf typed add) as wff.
  pose proof (VEnvWF_closed wff) as cl.
  pose proof (VCtxWF_closed cl wg) as cg.
  pose proof (VCtxWF_levelWF wff wg) as lg.
  eexists. exact (@ac_lift_back E c ci F wf typed add U edges verts G x y T
    ve vv cover wg old ig
    (proj1 (VIsDefEq_closedN cl hx cg)) (proj1 (VIsDefEq_levelWF hx lg)) ix
    (proj1 (VIsDefEq_closedN cl hy cg)) (proj1 (VIsDefEq_levelWF hy lg)) iy eq).
Qed.

Theorem cancel_constant : SpineCancellation F.
Proof.
  intros U G x y A u wg eq wt nz nx ny.
  destruct (@ac_forward_ctx_exists E c ci F wf typed add U G wg)
    as [g [vg [ig g_ok]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G _ _ _ eq)
    as [e [ve [left [right [_ d_ok]]]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G _ _ _ wt)
    as [a [va [_ [_ [_ a_ok]]]]].
  set (edges := g ++ e ++ a).
  set (verts := edge_endpoints edges).
  assert (gi : incl g edges) by (apply incl_appl, incl_refl).
  assert (ei : incl e edges) by (apply incl_appr, incl_appl, incl_refl).
  assert (ai : incl a edges) by (apply incl_appr, incl_appr, incl_refl).
  pose proof (ac_edges_valid_app vg (ac_edges_valid_app ve va)) as valid.
  pose proof (ac_verts_valid_endpoints valid) as vertices.
  pose proof (@edge_endpoints_in edges) as covers.
  pose proof (g_ok edges verts gi valid vertices covers) as ctx.
  pose proof (d_ok edges verts ei valid vertices covers) as de.
  pose proof (a_ok edges verts ai valid vertices covers) as ta.
  pose proof (incl_tran ig (edge_endpoints_incl gi)) as ig'.
  assert (inside : incl (edge_endpoints e ++ ctx_c_levels c G) verts).
  { apply incl_app; [exact (edge_endpoints_incl ei)|exact ig']. }
  set (f := erase_c c (ac_idx edges verts) (length G)).
  pose proof (@neutral_map f (fun _ => eq_refl) (fun _ _ => eq_refl)) as nm.
  pose proof (@sp U _ _ _ _ u ctx de ta nz (nm x nx) (nm y ny)) as h.
  exact (@restore_spine E F U G _ f (visible_typed U G verts)
    (fun _ => eq_refl) (fun _ _ => eq_refl) (visible_split wg)
    (restore_fresh valid vertices covers wg ig' ctx) x y nx ny
    (conj (ex_intro _ _ (VIsDefEq_refl_l eq)) (incl_tran left inside))
    (conj (ex_intro _ _ (VIsDefEq_refl_r eq)) (incl_tran right inside)) h).
Qed.
End Fresh.

Theorem pure_spine E : VEnvPureWF E -> SpineCancellation E.
Proof.
  induction 1 as [|E c ci F p ih wt add|E dv M p ih wt add].
  - exact cancel_empty.
  - exact (@cancel_constant _ _ _ _ (VEnvPureWF_wf p) wt add ih).
  - exact (@cancel_definition _ _ _ (VEnvPureWF_wf p) (pure_injectivity p) wt add ih).
Qed.

Theorem pure_spine_exact {E U G x y A u} :
  VEnvPureWF E -> VCtxWF E U G ->
  VHasType E U G x A -> VHasType E U G A (VSort u) ->
  ~ vlevel_equiv u VLZero -> Neutral x -> Neutral y ->
  (VIsDefEqU E U G x y <-> NeutralEq E U G x y).
Proof.
  intros p wg tx ta nz nx ny.
  pose proof (VEnvPureWF_wf p) as wf. pose proof (pure_injectivity p) as inj.
  split.
  - intro eq. exact (@pure_spine E p U G x y A u wg
      (VIsDefEqU_of_l wf inj wg eq tx) ta nz nx ny).
  - intro sp. exists A. exact (neutral_retype wf inj wg sp tx).
Qed.

Corollary pure_neutral_argument {E U G i j x y u} :
  VEnvPureWF E -> VCtxWF E U G ->
  VIsDefEq E U G (VApp (VBVar i) x) (VApp (VBVar j) y) (VSort u) ->
  i = j /\ VIsDefEqU E U G x y.
Proof.
  intros p wg eq.
  pose proof (VHasType_sort E U G u (VIsDefEq_sort_r (VEnvPureWF_wf p) wg eq)) as ty.
  pose proof (@pure_spine E p U G _ _ _ _ wg eq ty
    ltac:(intro h; specialize (h []); discriminate)
    (neu_app x (neu_var i)) (neu_app y (neu_var j))) as sp.
  inversion sp; subst. split; [|assumption].
  match goal with h : NeutralEq _ _ _ (VBVar _) _ |- _ => inversion h; reflexivity end.
Qed.

Print Assumptions cancel_constant.
Print Assumptions pure_spine.
Print Assumptions pure_spine_exact.
Print Assumptions pure_neutral_argument.
