(** Reconstruction of typing across a cut. The [conversion] premise is
    restricted to endpoints *already* typed at a common type in the
    smaller context. No typing after a cut is assumed in the conclusion.

    The only recursive use of conversion in the typing algorithm concerns
    pairs of types at a common sort, when checking an argument, a lambda
    annotation or a product operand. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import StrengthReduction StratReduction StrengthClosed.
From Cancel Require Export Subject Lift.
From Reach Require Retract Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := model.

Definition DownAt : Prop := forall U n k G H x y T,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VHasType E U G x T -> VHasType E U G y T ->
  VIsDefEqU E U H (vliftN n k x) (vliftN n k y) ->
  VIsDefEqU E U G x y.

Definition DownTypes : Prop := forall U n k G H A B u,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VHasType E U G A (VSort u) -> VHasType E U G B (VSort u) ->
  SortedEq E U H (vliftN n k A) (vliftN n k B) ->
  SortedEq E U G A B.

(** Exposing a function type only needs the shape of a product on the
    right. No lowering of its domain or body is presupposed. *)
Definition ExposeProduct : Prop := forall U n k G H X A B,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VIsType E U G X ->
  SortedEq E U H (vliftN n k X) (VForallE A B) ->
  exists C D, SortedEq E U G X (VForallE C D).

Lemma lookup_cut n k G H i T :
  VCtxLiftN n k G H -> VLookup H (vliftVar n i k) T ->
  exists R, VLookup G i R.
Proof.
  intros w lk. rewrite <- vlift_var_consN_skipN in lk.
  destruct (VLookup_weakU_inv (proj1 (VCtxLiftN_iff_VCtxLift' n k G H) w) lk)
    as [R [_ r]]. now exists R.
Qed.

Section Reconstruction.

Lemma align_type {U G x T R} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G x R ->
  SortedEq E U G T R.
Proof. exact (@strat_unique _ _ _ _ _ _ Retract.wf sorted_sorts sorted_pi). Qed.

Lemma align_eq {U G x y T} :
  VCtxWF E U G -> VHasType E U G x T -> VIsDefEqU E U G x y ->
  VIsDefEq E U G x y T.
Proof.
  intros wg tx [R eq].
  exact (strat_retype Retract.wf sorted_sorts sorted_pi wg tx eq).
Qed.

Lemma down_at_types : DownAt -> DownTypes.
Proof.
  intros down U n k G H A B u wg wh w a b [s eq].
  exists u. exact (align_eq wg a (down _ _ _ _ _ _ _ _ wg wh w a b (ex_intro _ _ eq))).
Qed.

Variable down : DownTypes.

Lemma down_types_any {U n k G H A B} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VIsType E U G A -> VIsType E U G B ->
  SortedEq E U H (vliftN n k A) (vliftN n k B) ->
  SortedEq E U G A B.
Proof.
  intros wg wh w [u a] [v b] [s eq].
  pose proof (VEnvWF_closed Retract.wf) as cl.
  pose proof (VIsDefEq_weakN cl a w) as la.
  pose proof (VIsDefEq_weakN cl b w) as lb.
  pose proof (Rank.unique wh lb
    (VIsDefEq_refl_r (Rank.align wh la eq))) as levels.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E U G v u (VIsDefEq_sort_r Retract.wf wg b)
      (VIsDefEq_sort_r Retract.wf wg a) levels) b) as b'.
  exact (@down _ _ _ _ _ _ _ _ wg wh w a b' (ex_intro _ _ eq)).
Qed.

Lemma down_check {U n k G H x T} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U G x -> VIsType E U G T ->
  VHasType E U H (vliftN n k x) (vliftN n k T) ->
  VHasType E U G x T.
Proof.
  intros wg wh w [R tx] ty ht.
  pose proof (VIsDefEq_weakN (VEnvWF_closed Retract.wf) tx w) as lt.
  destruct (down_types_any wg wh w (VIsDefEq_isType Retract.wf wg tx)
    ty (align_type wh lt ht)) as [s eq].
  exact (VDF_defeqDF eq tx).
Qed.

Lemma down_sort {U n k G H x u} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U G x -> VHasType E U H (vliftN n k x) (VSort u) ->
  VHasType E U G x (VSort u).
Proof.
  intros wg wh w tx ht.
  exact (down_check (T := VSort u) wg wh w tx
    (ex_intro _ (VLSucc u) (VHasType_sort E U G u (VIsDefEq_sort_r Retract.wf wh ht))) ht).
Qed.
End Reconstruction.

Section Recover.
Lemma expose_small : ExposeProduct.
Proof.
  intros U n k G H X A D wg wh w [u tx] eq.
  pose (W := {| arity := U; target := H; values := []; site_wf := wh |}).
  destruct (@observe_sorted W _ _ eq) as [_ [back _]].
  destruct (back _ _ (wh_pi A D)) as [C [F [h _]]].
  destruct (unlift_pi h) as [P [Q head]].
  exists P,Q,u. exact (subject_pi wg tx head).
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
  pose proof (VEnvWF_closed Retract.wf) as cl.
  pose proof (VIsDefEq_weakN cl fX w) as fx.
  destruct (@expose_small _ _ _ _ _ _ _ _ wg wh w
    (VIsDefEq_isType Retract.wf wg fX) (align_type wh fx fbig))
    as [C [D [s eq]]].
  pose proof (VDF_defeqDF eq fX) as fsmall.
  pose proof (VIsDefEq_weakN cl fsmall w) as lifted.
  destruct (proj1 (@sorted_pi U H A B (vliftN n k C) (vliftN n (S k) D) wh
    (align_type wh fbig lifted))) as [u dom].
  pose proof (proj1 (VHasType_forallE_inv Retract.wf (VIsDefEq_refl_r eq))) as tc.
  pose proof (down_check down wg wh w wa tc (VDF_defeqDF dom abig)) as ac.
  eexists. exact (VHasType_app fsmall ac).
Qed.

Theorem cut_recovers_typing U n k G H x :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U H (vliftN n k x) -> VExprWF E U G x.
Proof.
  revert k G H.
  induction x as [i|u|c us|f ih a ja|A ih b jb|A ih b jb];
    intros k G H wg wh w [t h]; cbn [vliftN] in h.
  - destruct (VHasType_bvar_inv Retract.wf wh h) as [T lk].
    destruct (lookup_cut w lk) as [R sm]. exists R; exact (VDF_bvar sm).
  - eexists. apply VHasType_sort. exact (VIsDefEq_sort_inv_l h).
  - destruct (VHasType_const_inv Retract.wf wh h) as [ci [hc [wf len]]].
    eexists. exact (@VHasType_const model U G c ci us hc wf len).
  - destruct (VHasType_app_inv Retract.wf wh h) as [C [D [fc ac]]].
    exact (recover_application wg wh w (ih _ _ _ wg wh w (ex_intro _ _ fc))
      (ja _ _ _ wg wh w (ex_intro _ _ ac)) fc ac).
  - destruct (VHasType_lam_inv Retract.wf wh h) as [[u big] body].
    pose proof (down_sort down wg wh w
      (ih _ _ _ wg wh w (ex_intro _ _ big)) big) as sm.
    destruct (jb _ _ _ (strat_cons wg sm) (strat_cons wh big)
      (VCtxLiftN_succ A w) body) as [T tb].
    eexists. exact (VHasType_lam sm tb).
  - destruct (VHasType_forallE_inv Retract.wf h) as [[u big] [v body]].
    pose proof (down_sort down wg wh w
      (ih _ _ _ wg wh w (ex_intro _ _ big)) big) as sm.
    pose proof (strat_cons wg sm) as g.
    pose proof (strat_cons wh big) as j.
    pose proof (VCtxLiftN_succ A w) as l.
    pose proof (down_sort down g j l (jb _ _ _ g j l (ex_intro _ _ body)) body)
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
    exact (down_sort down wg wh w
      (cut_recovers_typing (x := A) wg wh w (ex_intro _ _ a)) a).
Qed.
End Recover.


Theorem down_at_suffices : DownAt -> DefEqInjectivity E.
Proof.
  intros down. pose proof (down_at_types down) as dt.
  assert (apart : SortedHeadDisjoint E).
  { intros U G u A B wg h.
    pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
    destruct (@observe_sorted W _ _ h) as [_ [back _]].
    destruct (back _ _ (wh_pi A B)) as [C [D [absurd _]]]. inversion absurd. }
  apply (strat_build_injectivity Retract.wf sorted_sorts sorted_pi apart).
  intros U n k G H x y wh w [R eq].
  pose proof (cut_recovers_context dt w wh) as wg.
  destruct (cut_recovers_typing dt (x := x) wg wh w (ex_intro _ _ (VIsDefEq_refl_l eq)))
    as [A tx].
  pose proof (cut_recovers_typing dt (x := y) wg wh w (ex_intro _ _ (VIsDefEq_refl_r eq)))
    as ty.
  pose proof (VIsDefEq_weakN (VEnvWF_closed Retract.wf) tx w) as lifted.
  pose proof (align_eq wh lifted (ex_intro _ _ eq)) as aligned.
  exact (@down _ _ _ _ _ _ _ _ wg wh w tx
    (down_check dt wg wh w ty (VIsDefEq_isType Retract.wf wg tx)
      (VIsDefEq_refl_r aligned)) (ex_intro _ _ eq)).
Qed.

Theorem typed_iff : DefEqInjectivity E <-> DownAt.
Proof.
  split; [|apply down_at_suffices].
  intros inj U n k G H x y T wg wh w _ _.
  exact (proj1 (@defeq_weakN_iff E inj U n k G H x y wh w)).
Qed.

Theorem typed_lambda : constant_bottom_faithful E <-> DownAt.
Proof. rewrite <- last_field. exact typed_iff. Qed.

Print Assumptions lookup_cut.
Print Assumptions align_type.
Print Assumptions align_eq.
Print Assumptions down_at_types.
Print Assumptions down_types_any.
Print Assumptions down_check.
Print Assumptions down_sort.
Print Assumptions expose_small.
Print Assumptions recover_application.
Print Assumptions cut_recovers_typing.
Print Assumptions cut_recovers_context.
Print Assumptions down_at_suffices.
Print Assumptions typed_iff.
Print Assumptions typed_lambda.
