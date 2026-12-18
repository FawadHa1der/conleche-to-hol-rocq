(** Reduce the inversion of arbitrary computational neutral terms to
    the case of sorts and neutral result types. At a function type,
    evaluate both sides at a fresh variable. The codomain of the
    resulting application may mention this variable. Termination follows
    from induction on the semantic code, testing each Pi at its point.
    The extra variables remain in the conclusion. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import NestNeutral NestHeads NestSpine StrengthNorm
  StratChain StratEndpoints Subject StratWhnf.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition EnlargedSpine U G x y :=
  exists D, VCtxWF venv_empty U (D ++ G) /\
    SpineEq U (D ++ G) (vliftN (length D) 0 x) (vliftN (length D) 0 y).

Definition fresh_apply x := VApp (vlift x) (VBVar 0).

Lemma neutral_fresh x : Neutral x -> Neutral (fresh_apply x).
Proof.
  intro n. constructor. induction n; cbn [vlift vliftN]; constructor; assumption.
Qed.

Lemma spine_fresh_project U G A x y :
  EnlargedSpine U (A :: G) (fresh_apply x) (fresh_apply y) ->
  EnlargedSpine U G x y.
Proof.
  intros [D [wd h]]. exists (D ++ [A]).
  rewrite <- app_assoc, length_app. cbn [length app].
  split; [exact wd|].
  cbn [fresh_apply vliftN] in h. inversion h; subst.
  unfold vlift in *. now rewrite !vliftN_comp in *.
Qed.

Lemma eq_fresh U G A B x y :
  VIsDefEq venv_empty U G x y (VForallE A B) ->
  VIsDefEq venv_empty U (A :: G) (fresh_apply x) (fresh_apply y) B.
Proof.
  intro eq.
  pose proof (@VDF_appDF venv_empty U (A :: G) (vlift x) (vlift y) (VBVar 0) (VBVar 0)
    (vlift A) (vliftN 1 1 B)
    (VIsDefEq_weak A (VEnvWF_closed VEnvWF_empty) eq)
    (@VDF_bvar _ _ _ _ _ (VLookupZero A G))) as h.
  unfold vinst0 in h. now rewrite vinst_vliftN_bvar0 in h.
Qed.

Section Spine.
Context (pi : SortedPiCancellation venv_empty) (base : BaseSpineInversion).
Variable ls : list nat.

Lemma spine_at_base {U G x y A t u} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) -> vlevel_eval ls u <> 0 ->
  VIsDefEqU venv_empty U G x y -> Neutral x -> Neutral y ->
  VWHRedS venv_empty U vpat_empty G A t ->
  ((exists l, t = VSort l) \/ Neutral t) -> EnlargedSpine U G x y.
Proof.
  intros wg tx ta nz eq nx ny red canon.
  pose proof (subject_wh_star pi wg red ta) as change.
  exists []. split; [exact wg|]. cbn [length app]. rewrite !vliftN_zero.
  exact (@base _ _ _ _ _ _ wg (VDF_defeqDF change tx) (VIsDefEq_refl_r change)
    (fun e => nz (e ls)) eq nx ny canon).
Qed.

Lemma spine_code k P R :
  code ls k P R -> k <> 0 ->
  forall U G s A u x y, PointSub s -> Env ls G s s ->
    P = vsubst s A -> k = vlevel_eval ls u ->
    VCtxWF venv_empty U G -> VHasType venv_empty U G x A ->
    VHasType venv_empty U G A (VSort u) -> VIsDefEqU venv_empty U G x y ->
    Neutral x -> Neutral y -> EnlargedSpine U G x y.
Proof.
  intro c. induction c as
    [P l T w ext | P l T w ext per point_ok | P a b R w c ih ext
    |P a b i j R F T w d ihd c ihc ext per point_ok];
    intros nz U G s A u x y ps env ep ek wg tx ta eq nx ny;
    try contradiction; subst P.
  - destruct (recover_head ps ta wg w) as [t [r [_ n]]].
    exact (spine_at_base wg tx ta (fun z => nz (eq_trans ek z)) eq nx ny r (or_intror n)).
  - destruct (recover_head ps ta wg w) as [t [r [_ o]]].
    exact (spine_at_base wg tx ta (fun z => nz (eq_trans ek z)) eq nx ny r
             (or_introl (ex_intro _ l o))).
  - destruct (recover_head ps ta wg w) as [t [red [_ [X [Y [-> [-> ->]]]]]]].
    pose proof (subject_wh_star pi wg red ta) as change.
    destruct (VHasType_forallE_inv VEnvWF_empty (VIsDefEq_refl_r change)) as [[v dom] [q body]].
    pose proof (strat_cons wg dom) as wx.
    pose proof (valid_type (sound_strong (VIsDefEq_strong VEnvWF_empty wg dom)) env) as sem.
    pose proof (env_cons env sem (el_point sem)) as next.
    assert (ps' : PointSub (vsubst_cons s (point (vsubst s X)))).
    { intros [|m]; [now exists (vsubst s X)|exact (ps m)]. }
    pose proof (pc_point d) as dp.
    pose proof (c _ dp) as child. rewrite vinst_vlift_cons in child.
    pose proof (el_code (valid_type (sound_strong (VIsDefEq_strong VEnvWF_empty wx body)) next))
      as source.
    pose proof (proj1 (pc_unique child source)) as level.
    destruct eq as [Z h].
    pose proof (eq_fresh (VDF_defeqDF change
      (strat_retype VEnvWF_empty strat_empty_sorts pi wg tx h))) as test.
    apply (spine_fresh_project (A := X)).
    apply (ihc _ dp (Nat.neq_succ_0 j) U _ _ Y q _ _ ps' next
           (vinst_vlift_cons _ _ _) level wx (VIsDefEq_refl_l test) body
           (ex_intro _ _ test) (neutral_fresh nx) (neutral_fresh ny)).
Qed.
End Spine.

Theorem context_spine :
  SortedPiCancellation venv_empty -> BaseSpineInversion -> ContextSpineInversion.
Proof.
  intros pi base U G x y A u wg tx ta positive eq nx ny.
  destruct (strat_points (repeat 1 U) wg) as [s [ps env]].
  pose proof (el_code (valid_type (sound_strong (VIsDefEq_strong VEnvWF_empty wg ta)) env)) as c.
  assert (nz : vlevel_eval (repeat 1 U) u <> 0).
  { intro z. exact (positive (strat_rank_zero (VIsDefEq_sort_r VEnvWF_empty wg ta) z)). }
  exact (@spine_code pi base _ _ _ _ c nz U G s A u x y ps env
           eq_refl eq_refl wg tx ta eq nx ny).
Qed.

Print Assumptions spine_fresh_project.
Print Assumptions eq_fresh.
Print Assumptions spine_code.
Print Assumptions context_spine.
