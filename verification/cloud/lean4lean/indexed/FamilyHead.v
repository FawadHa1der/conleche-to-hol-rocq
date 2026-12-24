(** A neutral head applied to an arbitrary term. Cancellation is
    restricted to type-valued applications. The argument may itself
    mention any constants of the current environment. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition rigid E f := forall W G x y u, VCtxWF E W G ->
  VIsDefEq E W G (VApp f x) (VApp f y) (VSort u) -> VIsDefEqU E W G x y.

Lemma through_constant E c ci D f :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some D ->
  (forall idx depth, rigid E (erase_c c idx depth f)) -> rigid D f.
Proof.
  intros wf ty add old W G x y u ctx eq.
  destruct (ac_forward_ctx_exists wf ty add ctx) as [eg [vg [cg sg]]].
  destruct (ac_forward_exists wf ty add eq) as [ee [ve [cx [cy [_ se]]]]].
  set (es := eg ++ ee). set (vs := edge_endpoints es).
  pose proof (ac_edges_valid_app vg ve) as vv. fold es in vv.
  pose proof (ac_verts_valid_endpoints vv) as vert. fold vs in vert.
  assert (cover : forall a b, In (a,b) es -> In a vs /\ In b vs)
    by (intros a b h; exact (edge_endpoints_in h)).
  assert (g : incl eg es) by apply incl_appl, incl_refl.
  assert (e : incl ee es) by apply incl_appr, incl_refl.
  pose proof (sg es vs g vv vert cover) as ctx'.
  pose proof (se es vs e vv vert cover) as eq'.
  cbn [erase_c] in eq'.
  destruct (old _ _ _ _ _ _ _ ctx' eq') as [T same].
  assert (hg : incl (ctx_c_levels c G) vs)
    by (intros a h; exact (edge_endpoints_incl g (cg a h))).
  assert (arg : forall z,
    incl (expr_c_levels c (VApp f z)) (edge_endpoints ee ++ ctx_c_levels c G) ->
    incl (expr_c_levels c z) vs).
  { intros z inc a h. assert (hit : In a (expr_c_levels c (VApp f z))) by (apply in_or_app; right; exact h).
    destruct (in_app_or _ _ _ (inc a hit)) as [p|p].
    - exact (edge_endpoints_incl e p).
    - exact (hg a p). }
  pose proof (ac_wf1 wf ty add) as wd.
  pose proof (VEnvWF_closed wd) as cl.
  destruct (VIsDefEq_closedN cl eq (VCtxWF_closed cl ctx)) as [[_ a] [[_ b] _]].
  destruct (VIsDefEq_levelWF eq (VCtxWF_levelWF wd ctx)) as [[_ i] [[_ j] _]].
  eexists. exact (ac_lift_back wf ty add vv vert cover ctx ctx' hg
    a i (arg _ cx) b j (arg _ cy) same).
Qed.

Lemma through_definition E dv D f :
  VEnvWF E -> DefEqInjectivity E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some D ->
  rigid E (vunfold_const (vdv_name dv) (vdv_value dv) f) ->
  rigid (venv_add_defeq D (vdef_to_defeq dv)) f.
Proof.
  intros wf inj ty add old W G x y u ctx eq.
  pose proof (ad_wf2 wf ty add) as wd.
  pose proof (DefEqInjectivity_add_def wf inj ty add) as id.
  destruct (VHasType_app_inv wd ctx (VIsDefEq_refl_l eq)) as [A [B [_ a]]].
  destruct (VHasType_app_inv wd ctx (VIsDefEq_refl_r eq)) as [C [R [_ b]]].
  pose proof (ad_forward wf ty add eq) as image.
  cbn [vunfold_const] in image.
  destruct (old _ _ _ _ _ (ad_forward_ctx wf ty add ctx) image) as [T same].
  exact (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_hasType_unf wf ty add ctx a))
    (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_lift_back wf ty add ctx same))
      (ex_intro _ _ (VDF_symm (ad_hasType_unf wf ty add ctx b))))).
Qed.

Definition variables E := forall i, rigid E (VBVar i).
Definition undefined E c := forall d ls, venv_defeqs E d -> vdf_lhs d <> VConst c ls.

Lemma variables_pure E : VEnvPureWF E -> variables E.
Proof.
  induction 1 as [|A c ci D prev ih ty add|A dv D prev ih ty add].
  - intros i W G x y u ctx eq.
    exact (strat_neutral_argument (PatternParamsFor_empty empty_injectivity) ctx eq).
  - intro i. apply (through_constant (VEnvPureWF_wf prev) ty add).
    intros idx depth. exact (ih i).
  - intro i. apply (through_definition (VEnvPureWF_wf prev) (pure_injectivity prev) ty add).
    exact (ih i).
Qed.

Lemma fresh_head E c ci D :
  variables E -> VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some D ->
  forall us, rigid D (VConst c us).
Proof.
  intros vars wf ty add us. apply (through_constant wf ty add).
  intros idx depth. cbn [erase_c]. rewrite name_eqb_refl. apply vars.
Qed.

Lemma keep_head E c ci D n us :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some D ->
  n <> c -> rigid E (VConst n us) -> rigid D (VConst n us).
Proof.
  intros wf ty add diff old. apply (through_constant wf ty add).
  intros idx depth. cbn [erase_c]. destruct (name_eqb n c) eqn:e; [|exact old].
  now apply name_eqb_eq in e.
Qed.

Lemma keep_definition E dv D n us :
  VEnvWF E -> DefEqInjectivity E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some D ->
  n <> vdv_name dv -> rigid E (VConst n us) ->
  rigid (venv_add_defeq D (vdef_to_defeq dv)) (VConst n us).
Proof.
  intros wf inj ty add diff old. apply (through_definition wf inj ty add).
  cbn [vunfold_const]. destruct (name_eqb n (vdv_name dv)) eqn:e; [|exact old].
  now apply name_eqb_eq in e.
Qed.

Theorem opaque_head E c us :
  VEnvPureWF E -> undefined E c -> rigid E (VConst c us).
Proof.
  induction 1 as [|A n ci D prev ih ty add|A dv D prev ih ty add];intro free.
  - intros W G x y u ctx eq.
    destruct (VHasType_app_inv VEnvWF_empty ctx (VIsDefEq_refl_l eq)) as [a [b [f _]]].
    destruct (VHasType_const_inv VEnvWF_empty ctx f) as [? [h _]]. discriminate.
  - destruct (name_eqb c n) eqn:e.
    + apply name_eqb_eq in e. subst c.
      exact (@fresh_head A n ci D (variables_pure prev) (VEnvPureWF_wf prev) ty add us).
    + apply (keep_head (VEnvPureWF_wf prev) ty add); [intro q;subst n;now rewrite name_eqb_refl in e|].
      apply ih. intros d ls h. exact (free d ls (venv_ord_defeq (ac_ord add) h)).
  - apply (keep_definition (VEnvPureWF_wf prev) (pure_injectivity prev) ty add).
    + intro q. subst c. exact (free (vdef_to_defeq dv) _ (or_introl eq_refl) eq_refl).
    + apply ih. intros d ls h. exact (free d ls (venv_ord_defeq (ad_ord add) h)).
Qed.

Print Assumptions through_constant.
Print Assumptions through_definition.
Print Assumptions variables_pure.
Print Assumptions fresh_head.
Print Assumptions keep_head.
Print Assumptions keep_definition.
Print Assumptions opaque_head.
