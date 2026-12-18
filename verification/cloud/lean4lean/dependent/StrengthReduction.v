(** An exact reduction of the fourth field of LeanPort.DefEqInjectivity.
    The hard inverse-weakening direction can be tested with one *oldest*
    binder, of closed term shape Π X : Sort u, X. No inhabitant of this
    type, normalization theorem or injectivity premise is used below. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas.
Import ListNotations.
Unset Implicit Arguments.

Definition inverse_weakening (E : VEnv) :=
  forall U n k G H x y,
    VCtxWF E U H -> VCtxLiftN n k G H ->
    (VIsDefEqU E U H (vliftN n k x) (vliftN n k y) <-> VIsDefEqU E U G x y).

Definition bottom_at (u : VLevel) := VForallE (VSort u) (VBVar 0).

(** Restrict endpoints to terms already scoped over G. In particular the
    removed variable may occur in the derivation and its existential type,
    but the statement of the desired equality cannot refer to it. *)
Definition oldest_bottom_conservative (E : VEnv) :=
  forall U u G x y,
    vlevel_wf U u -> VCtxClosed G ->
    VCtxWF E U (G ++ [bottom_at u]) ->
    vclosedN (length G) x -> vclosedN (length G) y ->
    VIsDefEqU E U (G ++ [bottom_at u]) x y ->
    VIsDefEqU E U G x y.

Lemma bottom_type E U u G :
  vlevel_wf U u -> VIsType E U G (bottom_at u).
Proof.
  intro hu. exists (VLIMax (VLSucc u) u). apply VHasType_forallE.
  - apply VHasType_sort. exact hu.
  - exact (@VDF_bvar E U (VSort u :: G) 0 (VSort u)
                   (@VLookupZero (VSort u) G)).
Qed.

Lemma bottom_lookup u G :
  VLookup (G ++ [bottom_at u]) (length G) (bottom_at u).
Proof.
  induction G as [|A G ih].
  - exact (@VLookupZero (bottom_at u) []).
  - exact (@VLookupSucc A (G ++ [bottom_at u]) (length G) (bottom_at u) ih).
Qed.

Lemma lift_oldest (G : list VExpr) (T : VExpr) :
  VCtxClosed G -> VCtxLiftN 1 (length G) G (G ++ [T]).
Proof.
  induction G as [|A G ih]; intros closed.
  - apply VCtxLiftN_one.
  - destruct closed as [tail head].
    pose proof (@VCtxLiftN_succ 1 (length G) G (G ++ [T]) A (ih tail)) as h.
    rewrite (@vclosedN_vliftN_eq A 1 (length G) head) in h. exact h.
Qed.

Lemma wf_oldest E U G T :
  VEnvClosed E -> VCtxWF E U G -> VIsType E U [] T ->
  VCtxWF E U (G ++ [T]).
Proof.
  intros cl. induction G as [|A G ih]; intros wf ty.
  - exact (conj I ty).
  - destruct wf as [wg [u ta]]. split; [now apply ih|].
    pose proof (@VCtxWF_closed E U G cl wg) as cg.
    pose proof (@VIsDefEq_weakN E U G A A (VSort u) cl ta 1 (length G)
      (G ++ [T]) (lift_oldest G T cg)) as h.
    rewrite (@vclosedN_vliftN_eq A 1 (length G)
      (proj1 (@VIsDefEq_closedN E U G A A (VSort u) cl ta cg))) in h.
    now exists u.
Qed.

Lemma oldest_application E U G u A :
  VEnvClosed E -> VCtxWF E U G -> VHasType E U G A (VSort u) ->
  VHasType E U (G ++ [bottom_at u]) (VApp (VBVar (length G)) A) A.
Proof.
  intros cl wf ty.
  pose proof (@VCtxWF_closed E U G cl wf) as cg.
  pose proof (@VIsDefEq_weakN E U G A A (VSort u) cl ty 1 (length G)
    (G ++ [bottom_at u]) (lift_oldest G (bottom_at u) cg)) as h.
  rewrite (@vclosedN_vliftN_eq A 1 (length G)
    (proj1 (@VIsDefEq_closedN E U G A A (VSort u) cl ty cg))) in h.
  pose proof (@VHasType_app E U (G ++ [bottom_at u]) (VBVar (length G))
    A (VSort u) (VBVar 0) (@VDF_bvar _ _ _ _ _ (bottom_lookup u G)) h) as result.
  change (vinst0 (VBVar 0) A) with (vliftN 0 0 A) in result.
  now rewrite vliftN_zero in result.
Qed.

Lemma wf_instantiate E U D a A k H G :
  VEnvClosed E -> VHasType E U D a A ->
  VCtxInstN D a A k H G -> VCtxWF E U H -> VCtxWF E U G.
Proof.
  intros cl ta inst. induction inst as [|k H G B step ih].
  - intros [tail _]. exact tail.
  - intros [tail head]. split; [exact (ih tail)|].
    exact (@VIsType_instN E U D a A H B k G cl step head ta).
Qed.

Lemma insertion_decompose E U k G H :
  VCtxLiftN 1 k G H -> VCtxWF E U H ->
  exists D T, VCtxWF E U D /\ VIsType E U D T /\
   forall K a, VCtxInstN (D ++ K) a T k (H ++ K) (G ++ K).
Proof.
  intro step. remember 1 as width eqn:hw in step.
  induction step as [As G len |k G H A step ih]; intro wf.
  - destruct As as [|T [|S As]]; cbn in len; try lia.
    destruct wf as [tail head]. exists G,T. split; [exact tail|].
    split; [exact head|]. intros K a. apply VCtxInstN_zero.
  - destruct (ih (proj1 wf)) as [D [T [tail [head inst]]]].
    exists D,T. split; [exact tail|]. split; [exact head|].
    intros K a. subst width.
    pose proof (@VCtxInstN_succ (D ++ K) a T k (H ++ K) (G ++ K)
       (vliftN 1 k A) (inst K a)) as cut.
    rewrite vinst_vliftN, vliftN_zero in cut. exact cut.
Qed.

Lemma lift_shape n k G H :
  VCtxLiftN n k G H -> k <= length G /\ length H = n + length G.
Proof.
  intro step. induction step; cbn; rewrite ?length_app; lia.
Qed.

Lemma unlift_scope e n k d :
  k <= d -> vclosedN (n + d) (vliftN n k e) -> vclosedN d e.
Proof.
  revert k d. induction e as [i|u|c us|f ih a ka|A ih b kb|A ih b kb];
      cbn; intros k d bound closed; try exact I.
  - unfold vliftVar in closed. destruct (i <? k) eqn:h; try lia.
    apply Nat.ltb_lt in h. lia.
  - split; [eapply ih|eapply ka]; eauto; tauto.
  - destruct closed as [ha hb]. split; [exact (ih k d bound ha)|].
    apply (kb (S k) (S d)); [lia|]. now rewrite Nat.add_succ_r.
  - destruct closed as [ha hb]. split; [exact (ih k d bound ha)|].
    apply (kb (S k) (S d)); [lia|]. now rewrite Nat.add_succ_r.
Qed.

Lemma ctx_unlift_closed n k G H :
  VCtxLiftN n k G H -> VCtxClosed H -> VCtxClosed G.
Proof.
  intro step. induction step as [As G len|k G H A step ih].
  - clear len. induction As as [|T As ih]; intros h; [exact h|exact (ih (proj1 h))].
  - intros [tail head]. split; [exact (ih tail)|].
    destruct (lift_shape n k G H step) as [bound len]. rewrite len in head.
    exact (unlift_scope A n k (length G) bound head).
Qed.

Lemma oldest_necessary E :
  inverse_weakening E -> oldest_bottom_conservative E.
Proof.
  intros weak U u G x y _ cg wg hx hy h.
  apply (proj1 (weak U 1 (length G) G _ x y wg (lift_oldest G _ cg))).
  now rewrite (@vclosedN_vliftN_eq x 1 (length G) hx),
    (@vclosedN_vliftN_eq y 1 (length G) hy).
Qed.

Lemma cut_lifted E U D T k G H x y a :
  VEnvClosed E -> VHasType E U D a T -> VCtxInstN D a T k H G ->
  VIsDefEqU E U H (vliftN 1 k x) (vliftN 1 k y) ->
  VIsDefEqU E U G x y.
Proof.
  intros cl ta inst h.
  pose proof (@VIsDefEqU_instN E U D a T H _ _ k G cl inst h ta) as result.
  now rewrite !vinst_vliftN, !vliftN_zero in result.
Qed.

(** A single binder, at arbitrary depth, can be replaced with an oldest
    absurdity. The context nearer than the cut can be genuinely dependent.
    The original witnessing type of the equality is allowed to change. *)
Theorem single_to_bottom E U k G H x y :
  VEnvWF E -> VCtxLiftN 1 k G H -> VCtxWF E U H ->
  VIsDefEqU E U H (vliftN 1 k x) (vliftN 1 k y) ->
  exists u, vlevel_wf U u /\ VCtxClosed G /\
    VCtxWF E U (G ++ [bottom_at u]) /\
    vclosedN (length G) x /\ vclosedN (length G) y /\
    VIsDefEqU E U (G ++ [bottom_at u]) x y.
Proof.
  intros wf step wh [A h].
  pose proof (@VEnvWF_closed E wf) as cl.
  pose proof (@VCtxWF_closed E U H cl wh) as ch.
  destruct (@VIsDefEq_closedN E U H _ _ A cl h ch) as [cx [cy _]].
  destruct (insertion_decompose E U k G H step wh) as [D [T [wd [[u ty] inst]]]].
  pose proof (@VIsDefEq_sort_r E U D T T u wf wd ty) as hu.
  pose proof (oldest_application E U D u T cl wd ty) as ta.
  specialize (inst [bottom_at u] (VApp (VBVar (length D)) T)).
  exists u. split; [exact hu|]. split; [exact (ctx_unlift_closed 1 k G H step ch)|].
  split.
  - eapply wf_instantiate; [exact cl|exact ta|exact inst|].
    exact (wf_oldest E U H (bottom_at u) cl wh (bottom_type E U u [] hu)).
  - destruct (lift_shape 1 k G H step) as [bound len].
    split; [apply (unlift_scope x 1 k _ bound); now rewrite <- len|].
    split; [apply (unlift_scope y 1 k _ bound); now rewrite <- len|].
    pose proof (@VIsDefEq_weakN E U H _ _ A cl h 1 (length H)
      (H ++ [bottom_at u]) (lift_oldest H (bottom_at u) ch)) as h'.
    rewrite (@vclosedN_vliftN_eq _ 1 _ cx), (@vclosedN_vliftN_eq _ 1 _ cy) in h'.
    eapply cut_lifted; [exact cl|exact ta|exact inst|]. eexists; exact h'.
Qed.

Lemma single_inverse E :
  VEnvWF E -> oldest_bottom_conservative E ->
  forall U k G H x y, VCtxLiftN 1 k G H -> VCtxWF E U H ->
  VIsDefEqU E U H (vliftN 1 k x) (vliftN 1 k y) ->
  VIsDefEqU E U G x y.
Proof.
  intros wf old U k G H x y step wh h.
  destruct (single_to_bottom E U k G H x y wf step wh h)
    as [u [hu [cg [wg [hx [hy eq]]]]]].
  exact (old U u G x y hu cg wg hx hy eq).
Qed.

(** Transporting context well-formedness back across a cut requires a
    type-formation witness after the cut. The test expression Π _:A, Prop
    recovers such a witness by *typing* inversion, without any use of Π
    injectivity or uniqueness. *)
Lemma single_wf_inverse E :
  VEnvWF E -> oldest_bottom_conservative E ->
  forall U k G H, VCtxLiftN 1 k G H -> VCtxWF E U H -> VCtxWF E U G.
Proof.
  intros wf old U k G H step.
  remember 1 as width eqn:hw in step.
  induction step as [As G len|k G H A step ih]; intro wh.
  - clear len hw. induction As as [|T As ih]; [exact wh|exact (ih (proj1 wh))].
  - subst width. destruct wh as [tail [u ta]].
    split; [exact (ih tail)|].
    pose proof (@VHasType_forallE E U H _ _ _ _ ta
      (@VHasType_sort E U (vliftN 1 k A :: H) VLZero I)) as shell.
    destruct (single_inverse E wf old U k G H
      (VForallE A (VSort VLZero)) (VForallE A (VSort VLZero)) step tail
      (ex_intro _ _ shell)) as [V hv].
    exact (proj1 (@VHasType_forallE_inv E U G A (VSort VLZero) V wf hv)).
Qed.

Lemma lift_zero k G H : VCtxLiftN 0 k G H -> G = H.
Proof.
  intro step. remember 0 as width eqn:hw in step.
  induction step as [As G len|k G H A step ih].
  - destruct As; [reflexivity|cbn in len; lia].
  - subst width. now rewrite ih, vliftN_zero.
Qed.

Lemma lift_peel n k G H :
  VCtxLiftN (S n) k G H ->
  exists M, VCtxLiftN n k G M /\ VCtxLiftN 1 k M H.
Proof.
  intro step. remember (S n) as width eqn:hw in step.
  induction step as [As G len|k G H A step ih].
  - destruct As as [|T As]; cbn in len; [lia|].
    exists (As ++ G). split; [apply VCtxLiftN_zero; lia|apply VCtxLiftN_one].
  - destruct ih as [M [first last]]. subst width.
    exists (vliftN n k A :: M). split; [now apply VCtxLiftN_succ|].
    pose proof (@VCtxLiftN_succ 1 k M H (vliftN n k A) last) as lifted.
    now rewrite vliftN_comp in lifted.
Qed.

Theorem oldest_sufficient E :
  VEnvWF E -> oldest_bottom_conservative E -> inverse_weakening E.
Proof.
  intros wf old U n k G H x y wh step. split.
  - revert H wh step. induction n as [|n ih]; intros H wh step h.
    + rewrite (lift_zero k G H step). now rewrite !vliftN_zero in h.
    + destruct (lift_peel n k G H step) as [M [first last]].
      apply (ih M (single_wf_inverse E wf old U k M H last wh) first).
      apply (single_inverse E wf old U k M H _ _ last wh).
      now rewrite !vliftN_comp.
  - intros [A h]. eexists.
    exact (@VIsDefEq_weakN E U G x y A (@VEnvWF_closed E wf) h n k H step).
Qed.

Theorem weakening_iff_bottom E :
  VEnvWF E -> (inverse_weakening E <-> oldest_bottom_conservative E).
Proof.
  intro wf. split; [exact (oldest_necessary E)|exact (oldest_sufficient E wf)].
Qed.

Corollary weakening_iff_bottom_empty :
  inverse_weakening venv_empty <-> oldest_bottom_conservative venv_empty.
Proof. exact (weakening_iff_bottom _ VEnvWF_empty). Qed.

Print Assumptions single_to_bottom.
Print Assumptions weakening_iff_bottom.
Print Assumptions weakening_iff_bottom_empty.
