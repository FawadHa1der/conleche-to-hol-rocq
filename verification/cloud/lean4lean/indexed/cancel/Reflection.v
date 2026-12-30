(** A closed judgment in the LANGUAGE of the old theory need not be
    derivable there simply because it holds in the extended theory.
    What can be recovered exactly, with no prior typing in the old
    theory, is a derivation under finitely many extra variables. *)
From Stdlib Require Import PeanoNat.
From Cancel Require Export Abstract Filled.
From LeanPort Require Import SubstTheory StrongTyping InjectivityPreservation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Fresh.
Context {A E : VEnv} {c : name} {ci : VConstant}
        (wf : VEnvWF A) (ty : VConstantWF A ci) (add : venv_add_const A c ci = Some E).

Theorem finite_instances U x y T :
  vclosed x -> vclosed y -> vclosed T ->
  vexpr_no_const c x -> vexpr_no_const c y -> vexpr_no_const c T ->
  (VIsDefEq E U [] x y T <->
    exists vs, ac_verts_valid ci U vs /\ VIsDefEq A U (ac_cbot ci vs) x y T).
Proof.
  intros cx cy ct nx ny nt. split.
  - intro h. destruct (ac_forward_exists wf ty add h) as (d&vd&_&_&_&use).
    pose proof (ac_verts_valid_endpoints vd) as vv.
    pose proof (use d (edge_endpoints d) (incl_refl _) vd vv
      (fun a b p => edge_endpoints_in p)) as low.
    cbv zeta in low.
    rewrite (erase_c_no_const _ _ nx), (erase_c_no_const _ _ ny),
      (erase_c_no_const _ _ nt) in low.
    exists (edge_endpoints d). exact (conj vv low).
  - intros (vs&vv&h).
    pose proof (ac_subst_cbot_ctx wf ty add vv) as sub.
    pose proof (@VIsDefEq_substDF E U [] _ _ _ _ _ _ (ac_wf1 wf ty add) I sub
      (VEnvOrdered_preserve_VIsDefEq (ac_ord add) h)) as high.
    rewrite (vclosed_vsubst_eq _ cx), (vclosed_vsubst_eq _ cy),
      (vclosed_vsubst_eq _ ct) in high. exact high.
Qed.

Corollary finite_typing U x T :
  vclosed x -> vclosed T -> vexpr_no_const c x -> vexpr_no_const c T ->
  (VHasType E U [] x T <->
    exists vs, ac_verts_valid ci U vs /\ VHasType A U (ac_cbot ci vs) x T).
Proof. intros cx ct nx nt. exact (finite_instances U cx cx ct nx nx nt). Qed.
End Fresh.

Lemma omega_valid A : VConstantWF A omega.
Proof.
  split; [exact (bottom_type A 1 (VLParam 0) [] (Nat.lt_0_succ 0))|].
  split; [exact I|exact (Nat.lt_0_succ 0)].
Qed.

Theorem fill_injective A E c :
  VEnvWF A -> venv_add_const A c omega = Some E ->
  SortedSortInjectivity A -> SortedPiCancellation A -> SortedHeadDisjoint A ->
  DefEqInjectivity E.
Proof.
  intros wf add ss pi apart.
  exact (@omega_injectivity E c (ac_wf1 wf (omega_valid A) add)
    (ac_const1 add) (add_sorts wf (omega_valid A) add ss)
    (add_products wf (omega_valid A) add pi) (add_apart wf (omega_valid A) add apart)).
Qed.

Print Assumptions finite_instances.
Print Assumptions finite_typing.
Print Assumptions omega_valid.
Print Assumptions fill_injective.

(** For the polymorphic filler, the finite context consists precisely
    of bottom types at well-scoped levels. *)
Lemma omega_context U vs :
  ac_verts_valid omega U vs ->
  exists us, Forall (vlevel_wf U) us /\ ac_cbot omega vs = map bottom_at us.
Proof.
  induction vs as [|ls vs ih]; intro valid.
  - exists []. split; [constructor|reflexivity].
  - inversion valid as [|? ? [lv len] tail]; subst.
    destruct ls as [|u [|v rest]]; try discriminate.
    destruct (ih tail) as (us&w&e). inversion lv; subst.
    exists (u::us). split; [now constructor|].
    change (bottom_at u :: ac_cbot omega vs = bottom_at u :: map bottom_at us).
    now rewrite e.
Qed.

Lemma omega_instances U us :
  Forall (vlevel_wf U) us ->
  ac_verts_valid omega U (map (fun u => [u]) us) /\
    ac_cbot omega (map (fun u => [u]) us) = map bottom_at us.
Proof.
  induction 1 as [|u us w many [a b]].
  - split; [constructor|reflexivity].
  - split.
    + constructor; [split; [now repeat constructor|reflexivity]|exact a].
    + change (bottom_at u :: ac_cbot omega (map (fun v => [v]) us) =
        bottom_at u :: map bottom_at us). now rewrite b.
Qed.

Theorem fill_reflect A E c U x y T :
  VEnvWF A -> venv_add_const A c omega = Some E ->
  vclosed x -> vclosed y -> vclosed T ->
  vexpr_no_const c x -> vexpr_no_const c y -> vexpr_no_const c T ->
  (VIsDefEq E U [] x y T <->
   exists us, Forall (vlevel_wf U) us /\ VIsDefEq A U (map bottom_at us) x y T).
Proof.
  intros wf add cx cy ct nx ny nt.
  rewrite (finite_instances wf (omega_valid A) add U cx cy ct nx ny nt).
  split.
  - intros (vs&valid&h). destruct (omega_context valid) as (us&w&e).
    exists us. split; [exact w|now rewrite <-e].
  - intros (us&w&h). destruct (omega_instances w) as [valid e].
    exists (map (fun u => [u]) us). split; [exact valid|now rewrite e].
Qed.

Print Assumptions omega_context.
Print Assumptions omega_instances.
Print Assumptions fill_reflect.
