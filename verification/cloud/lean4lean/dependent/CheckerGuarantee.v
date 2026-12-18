(* SPDX-License-Identifier: Apache-2.0
   Consequences for the checker of a sound declarative environment.
   The method contracts in LeanPort.VerifyTypeChecker produce VTrExpr
   witnesses, up to definitional equality. Here we recover the literal
   VTrExprS endpoints, including the dependent bodies of products. *)
From Stdlib Require Import List.
From LeanPort Require Import
  Syntax Universes Checker SemanticModel DeclarativeTyping PatternConfluence
  CheckerSoundness VerifyExpr VerifyTypeChecker.
Import ListNotations.

Set Implicit Arguments.
Unset Strict Implicit.

Section Literal.
  Context {env : environment} {E : VEnv} {ps : list name}
    {g : context} {L : VLCtx}
    (sound : VEnvSound env E) (ctx : VTrCtx env E ps g L).
  Let wf := ves_wf sound.
  Let inj := ves_inj sound.
  Let good := VTrCtx_to_VCtxWF ctx.
  Let U := length ps.
  Let G := vl_ctx L.

  Lemma literal_typing e t x y :
    VTrExpr env E ps L e x ->
    VTrExpr env E ps L t y ->
    VHasType E U G x y ->
    exists a b, VTrExprS env E ps L e a /\
                VTrExprS env E ps L t b /\ VHasType E U G a b.
  Proof.
    intros [a [ra ax]] [b [rb tyEq]] xy.
    exists a, b. split; [exact ra|]. split; [exact rb|].
    exact (VHasType_conv_U wf inj good
      (VIsDefEqU_hasType_r wf inj good xy (VIsDefEqU_symm ax))
      (VIsDefEqU_symm tyEq)).
  Qed.

  Theorem literal_infer fuel e t :
    infer fuel env ps g e = Accept t ->
    exists a b, VTrExprS env E ps L e a /\
                VTrExprS env E ps L t b /\ VHasType E U G a b.
  Proof.
    intro h. destruct (infer_full_sound sound ctx h) as (x & y & ex & ty & xy).
    exact (literal_typing ex ty xy).
  Qed.

  Theorem literal_check fuel e t :
    check fuel env ps g e t = Accept tt ->
    exists a b u,
      VTrExprS env E ps L e a /\ VTrExprS env E ps L t b /\
      VHasType E U G b (VSort u) /\ VHasType E U G a b.
  Proof.
    intro h.
    destruct (check_full_sound sound ctx h)
      as (x & y & u & (a & ra & ax) & (b & rb & tyEq) & yu & xy).
    exists a, b, u. split; [exact ra|]. split; [exact rb|]. split.
    - exact (VIsDefEqU_hasType_r wf inj good yu (VIsDefEqU_symm tyEq)).
    - exact (VHasType_conv_U wf inj good
        (VIsDefEqU_hasType_r wf inj good xy (VIsDefEqU_symm ax))
        (VIsDefEqU_symm tyEq)).
  Qed.

  Theorem literal_defeq fuel e t :
    check_defeq fuel env ps g e t = Accept tt ->
    exists a b, VTrExprS env E ps L e a /\
                VTrExprS env E ps L t b /\ VIsDefEqU E U G a b.
  Proof.
    intro h.
    destruct (check_defeq_full_sound sound ctx h)
      as (x & y & T & (a & ra & ax) & (b & rb & tyEq) & xy).
    exists a, b. split; [exact ra|]. split; [exact rb|].
    exact (VIsDefEqU_trans wf inj good ax
      (VIsDefEqU_trans wf inj good (ex_intro _ T xy) (VIsDefEqU_symm tyEq))).
  Qed.

  Theorem literal_sort_pi fuel l n i A B :
    check_defeq fuel env ps g (ESort l) (EPi n i A B) <> Accept tt.
  Proof.
    intro h. destruct (literal_defeq h) as (a & b & ra & rb & ab).
    inversion ra; subst. inversion rb; subst.
    exact (defeq_sort_forallE_inv inj good ab).
  Qed.

  Theorem literal_pi_sort fuel l n i A B :
    check_defeq fuel env ps g (EPi n i A B) (ESort l) <> Accept tt.
  Proof.
    intro h. destruct (literal_defeq h) as (a & b & ra & rb & ab).
    inversion ra; subst. inversion rb; subst.
    exact (defeq_sort_forallE_inv inj good (VIsDefEqU_symm ab)).
  Qed.

  Theorem literal_pi_pi fuel n i A B m j C D :
    check_defeq fuel env ps g (EPi n i A B) (EPi m j C D) = Accept tt ->
    exists a b c d u v,
      VTrExprS env E ps L A a /\ VTrExprS env E ps (vl_push_lam L a) B b /\
      VTrExprS env E ps L C c /\ VTrExprS env E ps (vl_push_lam L c) D d /\
      VIsDefEq E U G a c (VSort u) /\
      VIsDefEq E U (a :: G) b d (VSort v).
  Proof.
    intro h. destruct (literal_defeq h) as (x & y & rx & ry & xy).
    inversion rx; subst. inversion ry; subst.
    destruct (VIsDefEqU_forallE_inv wf inj good xy) as [[u ac] [v bd]].
    do 6 eexists. repeat split; eassumption.
  Qed.

  Theorem literal_sort_sort fuel l m :
    check_defeq fuel env ps g (ESort l) (ESort m) = Accept tt ->
    exists u v, TrLevel ps l u /\ TrLevel ps m v /\ vlevel_equiv u v.
  Proof.
    intro h. destruct (literal_defeq h) as (x & y & rx & ry & xy).
    inversion rx; subst. inversion ry; subst.
    eexists _, _. split; [eassumption|]. split; [eassumption|].
    exact (defeq_sort_inv inj good xy).
  Qed.
End Literal.

(* All name assignments, including when ps repeats a parameter. *)
Lemma named_lookup (rho : name -> nat) ps n i :
  index_of_name ps n = Some i -> nth i (map rho ps) 0 = rho n.
Proof.
  revert i. induction ps as [|p ps IH]; intros i h; simpl in h; [discriminate|].
  destruct (name_eqb n p) eqn:e.
  - inversion h; subst. apply name_eqb_eq in e. subst. reflexivity.
  - destruct (index_of_name ps n) as [j|]; [|discriminate].
    inversion h; subst. exact (IH j eq_refl).
Qed.

Lemma named_eval (rho : name -> nat) ps l u :
  TrLevel ps l u -> vlevel_eval (map rho ps) u = level_eval rho l.
Proof.
  unfold TrLevel. revert u. induction l; intros u h; simpl in h; try discriminate.
  - inversion h. reflexivity.
  - destruct (vlevel_of_level ps l); [|discriminate].
    inversion h; subst. simpl. f_equal. apply IHl. reflexivity.
  - destruct (vlevel_of_level ps l1), (vlevel_of_level ps l2); try discriminate.
    inversion h; subst. simpl.
    rewrite (IHl1 _ eq_refl), (IHl2 _ eq_refl). reflexivity.
  - destruct (vlevel_of_level ps l1), (vlevel_of_level ps l2); try discriminate.
    inversion h; subst. simpl.
    rewrite (IHl1 _ eq_refl), (IHl2 _ eq_refl). reflexivity.
  - destruct (index_of_name ps n) eqn:e; [|discriminate].
    inversion h; subst. exact (named_lookup rho e).
Qed.

Theorem literal_sort_eval env E ps g L fuel l m :
  VEnvSound env E -> VTrCtx env E ps g L ->
  check_defeq fuel env ps g (ESort l) (ESort m) = Accept tt ->
  forall rho, level_eval rho l = level_eval rho m.
Proof.
  intros sound ctx h rho.
  destruct (literal_sort_sort sound ctx h) as (u & v & a & b & eq).
  rewrite <- (named_eval rho a), <- (named_eval rho b). apply eq.
Qed.

Print Assumptions literal_typing.
Print Assumptions literal_infer.
Print Assumptions literal_check.
Print Assumptions literal_defeq.
Print Assumptions literal_sort_pi.
Print Assumptions literal_pi_sort.
Print Assumptions literal_pi_pi.
Print Assumptions literal_sort_sort.
Print Assumptions named_eval.
Print Assumptions literal_sort_eval.
