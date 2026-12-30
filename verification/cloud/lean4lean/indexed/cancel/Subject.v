(** Reify machine heads in the original declarative judgment. Several
    heads forget annotations or arguments. Their witnesses include just
    enough typing data to justify the next beta or iota transition. *)
From Cancel Require Export Cancel.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation retype := (strat_retype Retract.wf sorted_sorts sorted_pi).

Lemma argument U G f a A D X Y :
  VCtxWF model U G ->
  VHasType model U G f (VForallE A D) -> VHasType model U G a A ->
  VHasType model U G f (VForallE X Y) -> VHasType model U G a X.
Proof.
  intros wg h t k.
  destruct (proj1 (sorted_pi wg
    (strat_unique Retract.wf sorted_sorts sorted_pi wg h k))) as [u eq].
  exact (VDF_defeqDF eq t).
Qed.

Lemma recursor_type U G u : vlevel_wf U u ->
  VHasType model U G (VConst F [u]) (recTy u).
Proof.
  intro w. exact (@VHasType_const model U G F (Build_VConstant 1 (recTy (VLParam 0)))
    [u] eq_refl (Forall_cons u w (Forall_nil _)) eq_refl).
Qed.

Definition reached U G e T h : Prop :=
  let eq := fun v => VIsDefEq model U G e v T in
  match h with
  | HSort u => eq (VSort u)
  | HPi A D => eq (VForallE A D)
  | HLam b => exists A, eq (VLam A b)
  | HB => eq B
  | HC => eq C
  | HF => exists u, vlevel_wf U u /\ eq (VConst F [u])
  | HM => exists u m, vlevel_wf U u /\ VHasType model U G m (motive u) /\
                    eq (VApp (VConst F [u]) m)
  | HReady g => exists u m, vlevel_wf U u /\ VHasType model U G m (motive u) /\
                    VHasType model U G g (vinst0 minor m) /\
                    eq (VApp (VApp (VConst F [u]) m) g)
  | HTag p => VHasType model U G p prop /\ eq (VApp C p)
  end.

Lemma reached_trans U G x y T h : VIsDefEq model U G x y T ->
  reached U G y T h -> reached U G x T h.
Proof.
  unfold reached. destruct h; intros eq k.
  all: repeat match goal with
       | h : exists _, _ |- _ => destruct h as [? ?]
       | h : _ /\ _ |- _ => destruct h
       end; eauto 8 using VDF_trans.
Qed.

Theorem subject_wh U G e T h :
  VCtxWF model U G -> VHasType model U G e T -> Wh e h -> reached U G e T h.
Proof.
  intros wg ty red. revert T ty.
  induction red as
    [u |A D|A b| | |u|f x _ ih|f x _ ih|f g _ ih|
     f g x p h _ ih _ ix _ ip|f x b h _ ih _ ib]; intros T ty.
  - exact ty.
  - exact ty.
  - exists A. exact ty.
  - exact ty.
  - exact ty.
  - destruct (VHasType_const_inv Retract.wf wg ty) as [ci [_ [wf _]]].
    inversion wf; subst. exists u. auto.
  - destruct (VHasType_app_inv Retract.wf wg ty) as [A [D [tf ta]]].
    pose proof (ih _ tf) as eq.
    split; [exact (argument wg (VIsDefEq_refl_r eq) ta (tc Focus.known _))|].
    exact (retype wg ty (VDF_appDF eq ta)).
  - destruct (VHasType_app_inv Retract.wf wg ty) as [A [D [tf tx]]].
    destruct (ih _ tf) as [u [wu eq]]. exists u, x. split; [exact wu|].
    split; [exact (argument wg (VIsDefEq_refl_r eq) tx (recursor_type G wu))|].
    exact (retype wg ty (VDF_appDF eq tx)).
  - destruct (VHasType_app_inv Retract.wf wg ty) as [A [D [tf tg]]].
    destruct (ih _ tf) as [u [m [wu [hm eq]]]].
    exists u, m. split; [exact wu|]. split; [exact hm|]. split.
    + exact (argument wg (VIsDefEq_refl_r eq) tg (VHasType_app (recursor_type G wu) hm)).
    + exact (retype wg ty (VDF_appDF eq tg)).
  - destruct (VHasType_app_inv Retract.wf wg ty) as [A [D [tf tx]]].
    destruct (ih _ tf) as [u [m [wu [hm [hg eq]]]]].
    destruct (ix _ tx) as [hp ctor].
    pose proof (retype wg ty (VDF_appDF eq ctor)) as step.
    pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
    pose proof (retype wg (VIsDefEq_refl_r step)
      (@iota_at W u m g p wu hm hg hp)) as next.
    exact (reached_trans (VDF_trans step next) (ip _ (VIsDefEq_refl_r next))).
  - destruct (VHasType_app_inv Retract.wf wg ty) as [A [D [tf tx]]].
    destruct (ih _ tf) as [X eq].
    pose proof (VIsDefEq_refl_r eq) as lam.
    destruct (VHasType_lam_inv Retract.wf wg lam) as [[u hX] [Y hb]].
    pose proof (argument wg lam tx (VHasType_lam hX hb)) as ha.
    pose proof (retype wg ty (VDF_appDF eq tx)) as step.
    pose proof (retype wg (VIsDefEq_refl_r step) (VDF_beta hb ha)) as next.
    exact (reached_trans (VDF_trans step next) (ib _ (VIsDefEq_refl_r next))).
Qed.

Corollary subject_pi U G X T A B : VCtxWF model U G ->
  VHasType model U G X T -> Wh X (HPi A B) -> VIsDefEq model U G X (VForallE A B) T.
Proof. intros wg ty wh. exact (subject_wh wg ty wh). Qed.

Print Assumptions argument.
Print Assumptions recursor_type.
Print Assumptions reached_trans.
Print Assumptions subject_wh.
Print Assumptions subject_pi.
