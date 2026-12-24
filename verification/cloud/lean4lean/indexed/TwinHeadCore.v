(** A type-valued application with two possibly different neutral heads.
    Reflection keeps both the arguments and the heads. In particular
    erasing two instances of one constant may give different variables. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity FamilyHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition splits E f g := forall W G x y u, VCtxWF E W G ->
  VIsDefEq E W G (VApp f x) (VApp g y) (VSort u) ->
  VIsDefEqU E W G f g /\ VIsDefEqU E W G x y.

Lemma cancel E f : splits E f f -> rigid E f.
Proof. intros h W G x y u ctx eq. exact (proj2 (h _ _ _ _ _ ctx eq)). Qed.

Lemma normal E U G i j x y u :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  VHasType E U G (VApp (VBVar i) x) (VSort u) ->
  VNormalEq E U G (VApp (VBVar i) x) (VApp (VBVar j) y) ->
  VIsDefEqU E U G (VBVar i) (VBVar j) /\ VIsDefEqU E U G x y.
Proof.
  intros wf inj wg ht h.
  inversion h as [| | |G0 f f' a a' A B hf hf' ha ha' ef ea | | | | |G0 P p p' hP hp hp']; subst.
  - destruct (VHasType_app_inv wf wg ht) as [C [D [funty arg]]].
    split; eexists; eassumption.
  - exact (conj (VNormalEq_defeq wf inj wg ef) (VNormalEq_defeq wf inj wg ea)).
  - exfalso. exact (strat_types_not_proofs wf inj wg ht hp hP).
Qed.

Theorem neutral E pat i j :
  PatternParamsFor E pat -> splits E (VBVar i) (VBVar j).
Proof.
  intros pp U G x y u wg h.
  pose proof (pp_wf pp) as wf.
  pose proof (pp_inj pp) as inj.
  destruct (VIsDefEq_church_rosser pp wg h)
    as [_ [_ [p [q [left [right middle]]]]]].
  destruct (strat_neutral_steps left) as [x' [-> xx']].
  destruct (strat_neutral_steps right) as [y' [-> yy']].
  pose proof (VParRedTS_hasType pp wg left (VIsDefEq_refl_l h)) as ht.
  destruct (normal wf inj wg ht middle) as [heads mid]. split; [exact heads|].
  destruct (VHasType_app_inv wf wg (VIsDefEq_refl_l h)) as [A [B [_ hx]]].
  destruct (VHasType_app_inv wf wg (VIsDefEq_refl_r h)) as [A' [B' [_ hy]]].
  exact (VIsDefEqU_trans wf inj wg (ex_intro _ _ (VParRedTS_defeq pp wg xx' hx))
    (VIsDefEqU_trans wf inj wg mid
      (ex_intro _ _ (VDF_symm (VParRedTS_defeq pp wg yy' hy))))).
Qed.

Lemma through_constant E c ci D f g :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some D ->
  (forall idx depth, splits E (erase_c c idx depth f) (erase_c c idx depth g)) -> splits D f g.
Proof.
  intros wf ty add old W G x y u ctx eq.
  destruct (ac_forward_ctx_exists wf ty add ctx) as [eg [vg [cg sg]]].
  destruct (ac_forward_exists wf ty add eq) as [ee [ve [cx [cy [_ se]]]]].
  set (es := eg ++ ee). set (vs := edge_endpoints es).
  pose proof (ac_edges_valid_app vg ve) as vv. fold es in vv.
  pose proof (ac_verts_valid_endpoints vv) as vert. fold vs in vert.
  assert (cover : forall a b, In (a,b) es -> In a vs /\ In b vs)
    by (intros a b h; exact (edge_endpoints_in h)).
  assert (gn : incl eg es) by apply incl_appl, incl_refl.
  assert (e : incl ee es) by apply incl_appr, incl_refl.
  pose proof (sg es vs gn vv vert cover) as ctx'.
  pose proof (se es vs e vv vert cover) as eq'.
  cbn [erase_c] in eq'.
  destruct (old _ _ _ _ _ _ _ ctx' eq') as [[F same] [T arg]].
  assert (hg : incl (ctx_c_levels c G) vs)
    by (intros a h; exact (edge_endpoints_incl gn (cg a h))).
  assert (both : forall p z,
    incl (expr_c_levels c (VApp p z)) (edge_endpoints ee ++ ctx_c_levels c G) ->
    incl (expr_c_levels c p) vs /\ incl (expr_c_levels c z) vs).
  { intros p z inc. assert (all : incl (expr_c_levels c (VApp p z)) vs).
    { intros a hit. destruct (in_app_or _ _ _ (inc a hit)) as [q|q].
      - exact (edge_endpoints_incl e q).
      - exact (hg a q). }
    split; intros a h; apply all, in_or_app; auto. }
  destruct (both _ _ cx) as [cf cx']. destruct (both _ _ cy) as [ch cy'].
  pose proof (ac_wf1 wf ty add) as wd.
  pose proof (VEnvWF_closed wd) as cl.
  destruct (VIsDefEq_closedN cl eq (VCtxWF_closed cl ctx)) as [[p a] [[q b] _]].
  destruct (VIsDefEq_levelWF eq (VCtxWF_levelWF wd ctx)) as [[r i] [[s j] _]].
  split.
  - eexists. exact (ac_lift_back wf ty add vv vert cover ctx ctx' hg p r cf q s ch same).
  - eexists. exact (ac_lift_back wf ty add vv vert cover ctx ctx' hg a i cx' b j cy' arg).
Qed.

Lemma through_definition E dv D f g :
  VEnvWF E -> DefEqInjectivity E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some D ->
  splits E (vunfold_const (vdv_name dv) (vdv_value dv) f)
           (vunfold_const (vdv_name dv) (vdv_value dv) g) ->
  splits (venv_add_defeq D (vdef_to_defeq dv)) f g.
Proof.
  intros wf inj ty add old W G x y u ctx eq.
  pose proof (ad_wf2 wf ty add) as wd.
  pose proof (DefEqInjectivity_add_def wf inj ty add) as id.
  destruct (VHasType_app_inv wd ctx (VIsDefEq_refl_l eq)) as [A [B [ft a]]].
  destruct (VHasType_app_inv wd ctx (VIsDefEq_refl_r eq)) as [C [R [gt b]]].
  pose proof (ad_forward wf ty add eq) as image. cbn [vunfold_const] in image.
  destruct (old _ _ _ _ _ (ad_forward_ctx wf ty add ctx) image) as [[F same] [T arg]].
  split.
  - exact (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_hasType_unf wf ty add ctx ft))
      (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_lift_back wf ty add ctx same))
        (ex_intro _ _ (VDF_symm (ad_hasType_unf wf ty add ctx gt))))).
  - exact (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_hasType_unf wf ty add ctx a))
      (VIsDefEqU_trans wd id ctx (ex_intro _ _ (ad_lift_back wf ty add ctx arg))
        (ex_intro _ _ (VDF_symm (ad_hasType_unf wf ty add ctx b))))).
Qed.

Definition variables E := forall i j, splits E (VBVar i) (VBVar j).
Definition uniform E c := forall us vs, splits E (VConst c us) (VConst c vs).

Lemma fresh_head E c ci D :
  variables E -> VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some D ->
  uniform D c.
Proof.
  intros vars wf ty add us vs. apply (through_constant wf ty add).
  intros idx depth. cbn [erase_c]. rewrite name_eqb_refl. apply vars.
Qed.

Theorem opaque E c :
  VEnvPureWF E -> undefined E c -> uniform E c.
Proof.
  assert (raw : forall D, VEnvPureWF D -> variables D).
  { induction 1 as [|A n ci D prev ih ty add|A dv D prev ih ty add]; intros i j.
    - exact (@neutral _ _ i j (PatternParamsFor_empty empty_injectivity)).
    - apply (through_constant (VEnvPureWF_wf prev) ty add). intros. apply ih.
    - apply (through_definition (VEnvPureWF_wf prev) (pure_injectivity prev) ty add). apply ih. }
  induction 1 as [|A n ci D prev ih ty add|A dv D prev ih ty add];intro free.
  - intros us vs W G x y u ctx eq.
    destruct (VHasType_app_inv VEnvWF_empty ctx (VIsDefEq_refl_l eq)) as [a [b [f _]]].
    destruct (VHasType_const_inv VEnvWF_empty ctx f) as [? [h _]]. discriminate.
  - destruct (name_eqb c n) eqn:e.
    + apply name_eqb_eq in e. subst c.
      exact (@fresh_head A n ci D (raw _ prev) (VEnvPureWF_wf prev) ty add).
    + intros us vs. apply (through_constant (VEnvPureWF_wf prev) ty add).
      intros idx depth. cbn [erase_c]. rewrite e. apply ih.
      intros d ls h. exact (free d ls (venv_ord_defeq (ac_ord add) h)).
  - intros us vs. apply (through_definition (VEnvPureWF_wf prev) (pure_injectivity prev) ty add).
    cbn [vunfold_const]. destruct (name_eqb c (vdv_name dv)) eqn:e.
    + apply name_eqb_eq in e. subst c. exfalso.
      exact (free (vdef_to_defeq dv) _ (or_introl eq_refl) eq_refl).
    + apply ih. intros d ls h. exact (free d ls (venv_ord_defeq (ad_ord add) h)).
Qed.

Print Assumptions cancel.
Print Assumptions normal.
Print Assumptions neutral.
Print Assumptions through_constant.
Print Assumptions through_definition.
Print Assumptions fresh_head.
Print Assumptions opaque.
