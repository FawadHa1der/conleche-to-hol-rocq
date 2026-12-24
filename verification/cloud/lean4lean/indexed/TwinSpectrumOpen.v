(** The selector test extends to every well-formed local context.
    The fresh sort variable in the separating example is placed above
    the old context. No substitution closing that context is needed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank StratClosed LimitDecl LimitHistory LimitTelescope
  LimitDependent SafeBeta TwinTyped.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Contextual.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).

Lemma choose U G b v A x y :
  VWHRedS E U vpat_empty G (VApp (VApp (VApp (tag b v) A) x) y) (side b x y).
Proof.
  destruct b; unfold tag, P, Q, projection, side;
    refine (VRTC_head (VWHR_app y (VWHR_app x (VWHR_beta G _ _ A))) _);
    refine (VRTC_head (VWHR_app y (VWHR_beta G _ _ x)) _);
    refine (VRTC_head (VWHR_beta G _ _ y) _);
    cbn; try rewrite vinst_vliftN; try rewrite vliftN_zero; exact VRTC_rfl.
Qed.

Lemma specialize_pair U G v A x y :
  VCtxWF E U G -> VIsDefEq E U G (P v) (Q v) (T v) ->
  VHasType E U G A (VSort v) -> VHasType E U G x A -> VHasType E U G y A ->
  VIsDefEq E U G x y A.
Proof.
  intros ctx eq ha hx hy.
  pose proof (VDF_appDF eq ha) as a. cbn in a. rewrite !vliftN_zero in a.
  pose proof (VDF_appDF a hx) as b. cbn in b. rewrite !vinst_vliftN, !vliftN_zero in b.
  pose proof (VDF_appDF b hy) as c. cbn in c. rewrite !vinst_vliftN_gen in c by lia.
  unfold vinst0 in c. rewrite vinst_vliftN,vliftN_zero in c.
  exact (VDF_trans (VDF_symm (safe_wh_star wf inj ctx
    (choose U G true v A x y) (VIsDefEq_refl_l c)))
    (VDF_trans c (safe_wh_star wf inj ctx (choose U G false v A x y) (VIsDefEq_refl_r c)))).
Qed.

Lemma positive U G w v :
  VCtxWF E U G -> vlevel_wf U w -> vlevel_wf U v -> vlevel_equiv (VLSucc w) v ->
  VIsDefEq E U G (P v) (Q v) (T v) -> False.
Proof.
  intros ctx ww wv ev eq.
  set (D := VSort w :: G).
  assert (wd : VCtxWF E U D) by
    (split; [exact ctx|exists (VLSucc w); exact (VHasType_sort E U G w ww)]).
  pose proof (@VDF_sortDF E U D (VLSucc w) v ww wv ev) as cast.
  pose proof (VDF_defeqDF cast (VHasType_sort E U D w ww)) as tw.
  assert (make : forall A, VHasType E U D A (VSort (VLSucc VLZero)) ->
    VHasType E U D (VForallE A (VBVar 1)) (VSort w)).
  { intros A t.
    refine (VDF_defeqDF
      (@VDF_sortDF E U D (VLIMax (VLSucc VLZero) w) w (conj I ww) ww _) _).
    - intro ls. cbn. unfold vlevel_imax_nat. destruct (vlevel_eval ls w); reflexivity.
    - eapply VDF_forallEDF; [exact t|].
      exact (@VDF_bvar E U _ 1 _ (VLookupSucc A (VLookupZero (VSort w) G))). }
  pose proof (VHasType_sort E U D VLZero I) as z.
  pose proof (VHasType_forallE z (VHasType_sort E U (VSort VLZero :: D) VLZero I)) as p.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E U D (VLIMax (VLSucc VLZero) (VLSucc VLZero))
      (VLSucc VLZero) (conj I I) I (fun _ => eq_refl)) p) as pp.
  pose proof (specialize_pair wd (VIsDefEq_weak (VSort w) (VEnvWF_closed wf) eq)
    tw (make _ z) (make _ pp)) as clash.
  destruct (VIsDefEqU_forallE_inv wf inj wd (ex_intro _ _ clash)) as [[s sep] _].
  exact (defeq_sort_forallE_inv inj wd (ex_intro _ _ sep)).
Qed.

Theorem open_exact U G v : VCtxWF E U G ->
  (VIsDefEqU E U G (P v) (Q v) <-> vlevel_wf U v /\ vlevel_equiv v VLZero).
Proof.
  intro ctx. split.
  - intros [A eq].
    pose proof (proj1 (proj1 (VIsDefEq_levelWF eq (VCtxWF_levelWF wf ctx)))) as wv.
    split;[exact wv|]. intros ls.
    destruct (vlevel_eval ls v) as [|n] eqn:k; [reflexivity|exfalso].
    pose proof (strat_subst_wf ls) as ok.
    pose proof (strat_subst_eval ls v) as same. rewrite k in same.
    pose proof (VIsDefEq_weak0 G (VEnvWF_closed wf)
      (VIsDefEq_instL (Forall_cons v wv (Forall_nil _)) (@tp E []))) as first.
    pose proof (VIsDefEqU_of_l wf inj ctx (ex_intro _ _ eq) first) as typed.
    exact (@positive 0 _ (strat_numeral n) (vlevel_inst (map strat_numeral ls) v)
      (strat_subst_ctx ls ctx) (strat_numeral_wf n) (vlevel_inst_wf_any v ok)
      (vlevel_equiv_symm same) (VIsDefEq_instL ok typed)).
  - intros [wv zv]. exists (T v).
    exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (proj2 (projections_exact wf inj wv) zv)).
Qed.
End Contextual.

Print Assumptions choose.
Print Assumptions specialize_pair.
Print Assumptions positive.
Print Assumptions open_exact.
