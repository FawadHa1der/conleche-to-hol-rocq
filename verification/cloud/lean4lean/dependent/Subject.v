(** Parallel and weak-head beta subject reduction assuming ordinary
    product cancellation only. The translation never uses the inverse
    of weakening. To handle beta, inspect the typing of the lambda at
    its own domain and transport the argument before contracting. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import SepFields StratChain StratEndpoints.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Subject.
Context (pi : SortedPiCancellation venv_empty).
Local Abbreviation retype :=
  (strat_retype VEnvWF_empty strat_empty_sorts pi).
Local Abbreviation unique :=
  (strat_unique VEnvWF_empty strat_empty_sorts pi).

Lemma subject_redex {U G A b a T} :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G (VApp (VLam A b) a) T ->
  exists u B, VHasType venv_empty U G A (VSort u) /\
    VHasType venv_empty U (A :: G) b B /\ VHasType venv_empty U G a A.
Proof.
  intros wg ty.
  destruct (VHasType_app_inv VEnvWF_empty wg ty) as [X [Y [fun_ty arg]]].
  destruct (VHasType_lam_inv VEnvWF_empty wg fun_ty) as [[u dom] [B body]].
  exists u, B. split; [exact dom|]. split; [exact body|].
  destruct (proj1 (@pi _ _ _ _ _ _ wg (unique wg fun_ty (VHasType_lam dom body))))
    as [w change].
  exact (VDF_defeqDF change arg).
Qed.

Theorem subject_par {U G x y T} :
  VCtxWF venv_empty U G -> VParRed x y -> VHasType venv_empty U G x T ->
  VIsDefEq venv_empty U G x y T.
Proof.
  intros wg red. revert G T wg.
  induction red as
    [i | u | c ls | f g a b rf ih ra ka | A A' b b' _ ih _ kb
    | A A' B B' _ ih _ kb | A b b' a a' _ ih _ ka];
    intros G T wg ty; try exact ty.
  - destruct (VHasType_app_inv VEnvWF_empty wg ty) as [X [Y [hf ha]]].
    exact (retype wg ty (VDF_appDF (ih _ _ wg hf) (ka _ _ wg ha))).
  - destruct (VHasType_lam_inv VEnvWF_empty wg ty) as [[u ha] [B hb]].
    exact (retype wg ty (VDF_lamDF (ih _ _ wg ha) (kb _ _ (strat_cons wg ha) hb))).
  - destruct (VHasType_forallE_inv VEnvWF_empty ty) as [[u ha] [v hb]].
    exact (retype wg ty (VDF_forallEDF (ih _ _ wg ha) (kb _ _ (strat_cons wg ha) hb))).
  - destruct (subject_redex wg ty) as [u [B [ha [hb arg]]]].
    pose proof (VDF_symm (ih _ _ (strat_cons wg ha) hb)) as body_back.
    pose proof (VDF_symm (ka _ _ wg arg)) as arg_back.
    pose proof (VDF_appDF (VDF_lamDF ha body_back) arg_back) as before.
    pose proof (VDF_beta (VIsDefEq_refl_l body_back) (VIsDefEq_refl_l arg_back)) as after.
    exact (retype wg ty (VDF_trans (VDF_symm before) after)).
Qed.

Theorem subject_par_star {U G x y T} :
  VCtxWF venv_empty U G -> VParRedStar x y -> VHasType venv_empty U G x T ->
  VIsDefEq venv_empty U G x y T.
Proof.
  intros wg red. induction red as [x|x y z r _ ih]; intro ty; [exact ty|].
  pose proof (subject_par wg r ty) as first.
  exact (VDF_trans first (ih (VIsDefEq_refl_r first))).
Qed.

Theorem subject_wh {U G x y T} :
  VCtxWF venv_empty U G -> VWHRed venv_empty U vpat_empty G x y ->
  VHasType venv_empty U G x T -> VIsDefEq venv_empty U G x y T.
Proof.
  intros wg wh ty.
  exact (subject_par wg
    (proj1 (VParRedT_vpat_empty_iff _ _ _ _ _) (VWHRed_parRed wh)) ty).
Qed.

Theorem subject_wh_star {U G x y T} :
  VCtxWF venv_empty U G -> VWHRedS venv_empty U vpat_empty G x y ->
  VHasType venv_empty U G x T -> VIsDefEq venv_empty U G x y T.
Proof.
  intros wg wh ty.
  exact (subject_par_star wg
    (proj1 (VParRedTS_vpat_empty_iff _ _ _ _ _) (VWHRedS_parRedS wh)) ty).
Qed.
End Subject.

Print Assumptions subject_redex.
Print Assumptions subject_par.
Print Assumptions subject_par_star.
Print Assumptions subject_wh.
Print Assumptions subject_wh_star.
