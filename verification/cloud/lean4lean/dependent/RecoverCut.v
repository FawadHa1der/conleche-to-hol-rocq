(** Reconstruct a type by following the syntax. The branching point is
    application. The inferred type of the function in the smaller context
    may have arbitrary syntax, while its target in the larger one is a
    product. Use weak-head exposure and reflection of raw reduction, then
    check the argument at the recovered domain. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import RecoverTyping SubjectRename StratChain StratEndpoints
  StratReduction StrengthReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Section Recover.
Variable pi_inv : SortedPiCancellation E.

Lemma expose_small : ExposeProduct.
Proof.
  intros U n k G H X A B wg wh w tx eq.
  rewrite <- vlift'_consN_skipN in eq.
  exact (sorted_pi_unlift' pi_inv
    (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) w) wg wh tx eq).
Qed.

Variable down : DownTypes.

Lemma recover_application {U n k G H f a A B} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U G f -> VExprWF E U G a ->
  VHasType E U H (vliftN n k f) (VForallE A B) ->
  VHasType E U H (vliftN n k a) A ->
  VExprWF E U G (VApp f a).
Proof.
  intros wg wh w [X fX] wa fbig abig.
  pose proof (VEnvWF_closed VEnvWF_empty) as cl.
  pose proof (VIsDefEq_weakN cl fX w) as fx.
  destruct (@expose_small _ _ _ _ _ _ _ _ wg wh w
    (VIsDefEq_isType VEnvWF_empty wg fX) (align_type pi_inv wh fx fbig))
    as [C [D [s eq]]].
  pose proof (VDF_defeqDF eq fX) as fsmall.
  pose proof (VIsDefEq_weakN cl fsmall w) as lifted.
  destruct (proj1 (@pi_inv U H A B (vliftN n k C) (vliftN n (S k) D) wh
    (align_type pi_inv wh fbig lifted))) as [u dom].
  pose proof (proj1 (VHasType_forallE_inv VEnvWF_empty (VIsDefEq_refl_r eq))) as tc.
  pose proof (down_check pi_inv down wg wh w wa tc (VDF_defeqDF dom abig)) as ac.
  eexists. exact (VHasType_app fsmall ac).
Qed.

Theorem cut_recovers_typing U n k G H x :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U H (vliftN n k x) -> VExprWF E U G x.
Proof.
  revert k G H.
  induction x as [i|u|c us|f ih a ja|A ih b jb|A ih b jb];
    intros k G H wg wh w [t h]; cbn [vliftN] in h.
  - destruct (VHasType_bvar_inv VEnvWF_empty wh h) as [T lk].
    destruct (lookup_cut w lk) as [R sm]. exists R; exact (VDF_bvar sm).
  - eexists. apply VHasType_sort. exact (VIsDefEq_sort_inv_l h).
  - destruct (VHasType_const_inv VEnvWF_empty wh h) as [ci [hc _]]. discriminate hc.
  - destruct (VHasType_app_inv VEnvWF_empty wh h) as [C [D [fc ac]]].
    exact (recover_application wg wh w (ih _ _ _ wg wh w (ex_intro _ _ fc))
      (ja _ _ _ wg wh w (ex_intro _ _ ac)) fc ac).
  - destruct (VHasType_lam_inv VEnvWF_empty wh h) as [[u big] body].
    pose proof (down_sort pi_inv down wg wh w
      (ih _ _ _ wg wh w (ex_intro _ _ big)) big) as sm.
    destruct (jb _ _ _ (strat_cons wg sm) (strat_cons wh big)
      (VCtxLiftN_succ A w) body) as [T tb].
    eexists. exact (VHasType_lam sm tb).
  - destruct (VHasType_forallE_inv VEnvWF_empty h) as [[u big] [v body]].
    pose proof (down_sort pi_inv down wg wh w
      (ih _ _ _ wg wh w (ex_intro _ _ big)) big) as sm.
    pose proof (strat_cons wg sm) as g.
    pose proof (strat_cons wh big) as j.
    pose proof (VCtxLiftN_succ A w) as l.
    pose proof (down_sort pi_inv down g j l (jb _ _ _ g j l (ex_intro _ _ body)) body)
      as sb.
    eexists. exact (VHasType_forallE sm sb).
Qed.

Theorem cut_recovers_context U n k G H :
  VCtxLiftN n k G H -> VCtxWF E U H -> VCtxWF E U G.
Proof.
  intro w. induction w as [As G len|k G H A w ih].
  - clear len. induction As as [|A As ih]; [auto|].
    intros [tail _]. exact (ih tail).
  - intros [wh [u a]]. pose proof (ih wh) as wg.
    split; [exact wg|]. exists u.
    exact (down_sort pi_inv down wg wh w
      (cut_recovers_typing (x := A) wg wh w (ex_intro _ _ a)) a).
Qed.
End Recover.

Theorem down_at_suffices :
  SortedPiCancellation E -> DownAt -> DefEqInjectivity E.
Proof.
  intros pi down. pose proof (down_at_types pi down) as dt.
  apply (strat_build_injectivity VEnvWF_empty strat_empty_sorts pi strat_empty_apart).
  intros U n k G H x y wh w [R eq].
  pose proof (cut_recovers_context pi dt w wh) as wg.
  destruct (cut_recovers_typing pi dt (x := x) wg wh w (ex_intro _ _ (VIsDefEq_refl_l eq)))
    as [A tx].
  pose proof (cut_recovers_typing pi dt (x := y) wg wh w (ex_intro _ _ (VIsDefEq_refl_r eq)))
    as ty.
  pose proof (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) tx w) as lifted.
  pose proof (align_eq pi wh lifted (ex_intro _ _ eq)) as aligned.
  exact (@down _ _ _ _ _ _ _ _ wg wh w tx
    (down_check pi dt wg wh w ty (VIsDefEq_isType VEnvWF_empty wg tx)
      (VIsDefEq_refl_r aligned)) (ex_intro _ _ eq)).
Qed.

Print Assumptions expose_small.
Print Assumptions recover_application.
Print Assumptions cut_recovers_typing.
Print Assumptions cut_recovers_context.
Print Assumptions down_at_suffices.
