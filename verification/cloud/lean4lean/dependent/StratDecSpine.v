(** Compare two neutral terms at a non-proof type. The prefix is
    compared before the last argument. Only a successful prefix gives
    a common type to the arguments. *)
From Joint Require Import StratDecSpec NestView EmptyKernel Injectivity SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition CompareAt := list VExpr -> VExpr -> VExpr -> option bool.

Fixpoint compareSpines (c : CompareAt) G x y {struct x} :=
  match x, y with
  | VBVar i, VBVar j => Some (Nat.eqb i j)
  | VApp f a, VApp g b => optAnd (compareSpines c G f g) (c G a b)
  | _, _ => Some false
  end.

Lemma spine_drop {U G x y D} :
  VCtxWF E U (D ++ G) ->
  SpineEq U (D ++ G) (vliftN (length D) 0 x) (vliftN (length D) 0 y) ->
  SpineEq U G x y.
Proof.
  intros wd. revert y. induction x as [i| | |f ih a _| |];
    intros [j| | |g b| |] sp; cbn [vliftN] in sp; inversion sp; subst.
  - assert (e : i = j) by (apply (proj1 (vliftVar_inj (length D) 0 i j)); congruence).
    subst. constructor.
  - apply spine_app; [now apply ih|].
    apply (proj1 (defeq_weakN_iff empty_injectivity wd (VCtxLiftN_zero D G eq_refl))).
    assumption.
Qed.

Theorem empty_spine_inversion : SpineInversion.
Proof.
  intros U G x y A u wg tx ty pos eq nx ny.
  destruct (@empty_spines U G x y A u wg tx ty pos eq nx ny) as [D [wd sp]].
  exact (spine_drop wd sp).
Qed.

Lemma settle_spine {c k U G x y i j} :
  Success c k -> VCtxWF E U G ->
  VExprWF E U G x -> VExprWF E U G y ->
  NormNeutral U G x i -> NormNeutral U G y j ->
  ((exists a, x = VBVar a) \/ 2*i + 2*j < k) ->
  Settles (fun n => compareSpines (c n) G x y) (SpineEq U G x y).
Proof.
  intros ih wg tx ty nx. revert y wg tx ty.
  induction nx as [G a i|G f a i nf rec na];
    intros y wg tx ty ny le; destruct ny as [G b j|G g b j ng nb].
  - exists (Nat.eqb a b), 0. split; [reflexivity|].
    rewrite Nat.eqb_eq. split; [intros ->; constructor|intro h; inversion h; reflexivity].
  - apply settles_false. intro h. inversion h.
  - apply settles_false. intro h. inversion h.
  - destruct le as [[? bad]|le]; [discriminate|].
    destruct (VExprWF_app_inv VEnvWF_empty wg tx) as [A [B [hf ha]]].
    destruct (VExprWF_app_inv VEnvWF_empty wg ty) as [C [D [hg hb]]].
    cbn [compareSpines].
    apply (settles_iff (P := SpineEq U G f g /\ VIsDefEqU E U G a b)).
    + apply settles_and.
      * exact (rec _ wg (ex_intro _ _ hf) (ex_intro _ _ hg) ng (or_intror le)).
      * intro sp. pose proof (spine_retype wg sp hf) as fg.
        destruct (proj1 (empty_sorted_pi wg (empty_unique wg hg (VIsDefEq_refl_r fg))))
          as [u dom].
        exact (@ih U G a b A _ _ le wg ha (VDF_defeqDF dom hb) (b_norm na) (b_norm nb)).
    + split; [intros [sp arg]; now apply spine_app|intro sp; inversion sp; auto].
Qed.

Lemma settle_neutral {c k U G x y i j T u} :
  Success c k -> VCtxWF E U G ->
  VHasType E U G x T -> VHasType E U G y T ->
  VHasType E U G T (VSort u) -> ~ vlevel_equiv u VLZero ->
  NormNeutral U G x i -> NormNeutral U G y j ->
  ((exists a, x = VBVar a) \/ 2*i + 2*j < k) ->
  Settles (fun n => compareSpines (c n) G x y) (VIsDefEqU E U G x y).
Proof.
  intros ih wg tx ty ht pos nx ny le.
  apply (settles_iff (settle_spine ih wg (ex_intro _ _ tx) (ex_intro _ _ ty) nx ny le)).
  split.
  - intro sp. exists T. exact (spine_retype wg sp tx).
  - intro eq. exact (@empty_spine_inversion U G x y T u wg tx ht pos eq
      (norm_neutral nx) (norm_neutral ny)).
Qed.

Print Assumptions empty_spine_inversion.
Print Assumptions settle_neutral.
