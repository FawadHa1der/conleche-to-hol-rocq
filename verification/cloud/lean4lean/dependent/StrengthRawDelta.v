(** Bidirectional removal of a definition on arbitrary raw inputs.
    When a definition ignores a parameter, unfolding can erase evidence
    of a malformed level vector. The visible-occurrence check rules this
    out. All other checks follow from typing of the unfolded syntax. *)
From Joint Require Import StratVisible StrengthDecDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Visible.
Context {M : VEnv} {c : name} {ci : VConstant}
  (wf : VEnvWF M) (self : venv_constants M c = Some ci).
Variable U : nat.

Lemma visible_term_valid x {G T} :
  VCtxWF M U G -> VHasType M U G x T ->
  ac_verts_valid ci U (expr_c_levels c x).
Proof.
  revert G T. induction x as [i|u|m ls|f ih a ia|A ih b ib|A ih b ib];
    intros G T wg tx; cbn [expr_c_levels]; try constructor.
  - destruct (name_eqb m c) eqn:mc; [|constructor].
    apply name_eqb_eq in mc. subst m.
    destruct (VHasType_const_inv wf wg tx) as [ci' [lookup valid]].
    rewrite self in lookup. injection lookup as <-. now constructor.
  - destruct (VHasType_app_inv wf wg tx) as [A [B [tf ta]]].
    exact (visible_app (ih _ _ wg tf) (ia _ _ wg ta)).
  - destruct (VHasType_lam_inv wf wg tx) as [[u ha] [B tb]].
    exact (visible_app (ih _ _ wg ha) (ib _ _ (vctx_cons wg ha) tb)).
  - destruct (VHasType_forallE_inv wf tx) as [[u ha] [v tb]].
    exact (visible_app (ih _ _ wg ha) (ib _ _ (vctx_cons wg ha) tb)).
Qed.

Lemma visible_context_valid G :
  VCtxWF M U G -> ac_verts_valid ci U (ctx_c_levels c G).
Proof.
  induction G as [|A G ih]; [constructor|].
  intros [wg [u ha]].
  exact (visible_app (visible_term_valid wg ha) (ih wg)).
Qed.

Lemma visible_delta_valid {G x y} :
  VCtxWF M U G -> VIsDefEqU M U G x y ->
  ac_verts_valid ci U (visible c G x y).
Proof.
  intros wg [T h]. exact (visible_app (visible_context_valid wg)
    (visible_app (visible_term_valid wg (VIsDefEq_refl_l h))
                 (visible_term_valid wg (VIsDefEq_refl_r h)))).
Qed.
End Visible.

Section Delta.
Context {E F : VEnv} {dv : VDefVal}
  (wf : VEnvWF E) (inj : DefEqInjectivity E) (valid : VDefValWF E dv)
  (add : venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F).
Let M := venv_add_defeq F (vdef_to_defeq dv).
Let c := vdv_name dv.
Let ci := vdv_to_constant dv.
Let f := vunfold_const c (vdv_value dv).
Let wm : VEnvWF M := ad_wf2 wf valid add.
Let im : DefEqInjectivity M := DefEqInjectivity_add_def wf inj valid add.
Let self : venv_constants M c = Some ci :=
  venv_add_const_lookup_self _ _ _ add.
Variable U : nat.

(** Unfolded syntax on the left fixes the context for the dependent
    body. Staying in this orientation avoids any need to perform
    conversion on the context before the recursive call. *)
Lemma delta_restore x {G T} :
  VCtxWF M U G -> ac_verts_valid ci U (expr_c_levels c x) ->
  VHasType M U G (f x) T -> VIsDefEq M U G (f x) x T.
Proof.
  revert G T. induction x as [i|u|m ls|g ih a ia|A ih b ib|A ih b ib];
    intros G T wg guard tx; cbn [expr_c_levels] in guard.
  - exact tx.
  - exact tx.
  - unfold f in tx |- *. cbn [vunfold_const] in tx |- *.
    destruct (name_eqb m c) eqn:mc; [|exact tx].
    apply name_eqb_eq in mc. subst m. inversion guard as [|q qs [wl len] _]; subst.
    pose proof (@VHasType_const M U G c ci ls self wl len) as ht.
    pose proof (VDF_symm (ad_hasType_unf wf valid add wg ht)) as hu.
    cbn [vunfold_const] in hu.
    rewrite name_eqb_refl in hu.
    exact (VIsDefEqU_of_l wm im wg (ex_intro _ _ hu) tx).
  - unfold ac_verts_valid in guard. apply Forall_app in guard as [gf ga].
    destruct (VHasType_app_inv wm wg tx) as [A [B [tg ta]]].
    pose proof (VDF_appDF (ih _ _ wg gf tg) (ia _ _ wg ga ta)) as h.
    exact (VIsDefEqU_of_l wm im wg (ex_intro _ _ h) tx).
  - unfold ac_verts_valid in guard. apply Forall_app in guard as [ga gb].
    destruct (VHasType_lam_inv wm wg tx) as [[u ta] [B tb]].
    pose proof (VDF_lamDF (ih _ _ wg ga ta) (ib _ _ (vctx_cons wg ta) gb tb)) as h.
    exact (VIsDefEqU_of_l wm im wg (ex_intro _ _ h) tx).
  - unfold ac_verts_valid in guard. apply Forall_app in guard as [ga gb].
    destruct (VHasType_forallE_inv wm tx) as [[u ta] [v tb]].
    pose proof (VDF_forallEDF (ih _ _ wg ga ta) (ib _ _ (vctx_cons wg ta) gb tb)) as h.
    exact (VIsDefEqU_of_l wm im wg (ex_intro _ _ h) tx).
Qed.

Lemma delta_restore_context G :
  ac_verts_valid ci U (ctx_c_levels c G) -> VCtxWF E U (map f G) -> VCtxWF M U G.
Proof.
  induction G as [|A G ih]; [intros; exact I|].
  intros guard [wg [u ha]].
  unfold ac_verts_valid, ctx_c_levels in guard. cbn in guard.
  apply Forall_app in guard as [ga gg].
  pose proof (ih gg wg) as wmG.
  pose proof (ad_lift_back wf valid add wmG ha) as ta.
  split; [exact wmG|]. exists u. exact (VIsDefEq_refl_r (delta_restore wmG ga ta)).
Qed.

Lemma delta_raw_case G x y :
  (ac_verts_valid ci U (visible c G x y) /\
   VCtxWF E U (map f G) /\ VIsDefEqU E U (map f G) (f x) (f y) <->
   VCtxWF M U G /\ VIsDefEqU M U G x y).
Proof.
  split.
  - intros [guard [wg [T h]]]. destruct (visible_spec c G x y) as [cg [cx cy]].
    pose proof (delta_restore_context (visible_sub guard cg) wg) as wmG.
    pose proof (ad_lift_back wf valid add wmG h) as eq.
    pose proof (delta_restore wmG (visible_sub guard cx) (VIsDefEq_refl_l eq)) as ex.
    pose proof (delta_restore wmG (visible_sub guard cy) (VIsDefEq_refl_r eq)) as ey.
    split; [exact wmG|]. exists T.
    exact (VDF_trans (VDF_symm ex) (VDF_trans eq ey)).
  - intros [wg [T h]]. split.
    + exact (visible_delta_valid wm self wg (ex_intro _ T h)).
    + split; [exact (ad_forward_ctx wf valid add wg)|].
      exists (f T). exact (ad_forward wf valid add h).
Qed.
End Delta.

Theorem delta_raw_convert {E F dv U G x y} :
  VEnvWF E -> DefEqInjectivity E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  let M := venv_add_defeq F (vdef_to_defeq dv) in
  let f := vunfold_const (vdv_name dv) (vdv_value dv) in
  (ac_verts_valid (vdv_to_constant dv) U (visible (vdv_name dv) G x y) /\
   VCtxWF E U (map f G) /\ VIsDefEqU E U (map f G) (f x) (f y) <->
   VCtxWF M U G /\ VIsDefEqU M U G x y).
Proof.
  intros wf inj valid add. exact (@delta_raw_case E F dv wf inj valid add U G x y).
Qed.

Print Assumptions visible_delta_valid.
Print Assumptions delta_restore.
Print Assumptions delta_restore_context.
Print Assumptions delta_raw_convert.
