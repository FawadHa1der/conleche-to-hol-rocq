(** Generalization of Joint.Subject.subject_par to well-formed environments
    satisfying the four injectivity fields. This concerns ordinary beta
    reduction. No assumption on confluence of extra rules is needed. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem safe_beta {E} (wf : VEnvWF E) (inj : DefEqInjectivity E) :
  forall U G x y T, VCtxWF E U G -> VParRed x y ->
    VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  intros U G x y T wg red. revert G T wg.
  induction red as
    [i | u | c ls | f g a b _ ih _ ka | A A' b b' _ ih _ kb
    | A A' B B' _ ih _ kb | A b b' a a' _ ih _ ka];
    intros G T wg ty; try exact ty.
  - destruct (VHasType_app_inv wf wg ty) as [X [Y [hf ha]]].
    exact (VIsDefEq_trans_l wf inj wg ty (VDF_appDF (ih _ _ wg hf) (ka _ _ wg ha))).
  - destruct (VHasType_lam_inv wf wg ty) as [[u ha] [B hb]].
    exact (VIsDefEq_trans_l wf inj wg ty
      (VDF_lamDF (ih _ _ wg ha) (kb _ _ (vctx_cons wg ha) hb))).
  - destruct (VHasType_forallE_inv wf ty) as [[u ha] [v hb]].
    exact (VIsDefEq_trans_l wf inj wg ty
      (VDF_forallEDF (ih _ _ wg ha) (kb _ _ (vctx_cons wg ha) hb))).
  - (* The application may type the lambda at a converted product.
       Recover its own domain before instantiating the reduced body. *)
    destruct (VHasType_app_inv wf wg ty) as [X [Y [hf hx]]].
    destruct (VHasType_lam_inv wf wg hf) as [[u ha] [B hb]].
    destruct (VIsDefEqU_forallE_inv wf inj wg
      (VIsDefEq_uniqU wf inj wg hf (VHasType_lam ha hb))) as [[w dom] _].
    pose proof (VDF_symm (ih _ _ (vctx_cons wg ha) hb)) as body_back.
    pose proof (VDF_symm (ka _ _ wg (VDF_defeqDF dom hx))) as arg_back.
    pose proof (VDF_appDF (VDF_lamDF ha body_back) arg_back) as before.
    pose proof (VDF_beta (VIsDefEq_refl_l body_back) (VIsDefEq_refl_l arg_back)) as after.
    exact (VIsDefEq_trans_l wf inj wg ty (VDF_trans (VDF_symm before) after)).
Qed.

Theorem safe_beta_star {E} (wf : VEnvWF E) (inj : DefEqInjectivity E) :
  forall U G x y T, VCtxWF E U G -> VParRedStar x y ->
    VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  intros U G x y T wg red. induction red as [x|x y z r _ ih]; intro ty; [exact ty|].
  pose proof (@safe_beta E wf inj U G x y T wg r ty) as first.
  exact (VDF_trans first (ih (VIsDefEq_refl_r first))).
Qed.

Theorem safe_wh_star {E} (wf : VEnvWF E) (inj : DefEqInjectivity E) :
  forall U G x y T, VCtxWF E U G -> VWHRedS E U vpat_empty G x y ->
    VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  intros U G x y T wg wh ty.
  exact (@safe_beta_star E wf inj U G x y T wg
    (proj1 (VParRedTS_vpat_empty_iff _ _ _ _ _) (VWHRedS_parRedS wh)) ty).
Qed.

Print Assumptions safe_beta.
Print Assumptions safe_beta_star.
Print Assumptions safe_wh_star.
