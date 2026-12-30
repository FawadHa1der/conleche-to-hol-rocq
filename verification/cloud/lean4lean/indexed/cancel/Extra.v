(** The declared equation relates two closed abstractions, while the
    machine computes after three applications. Test both sides at the
    same left arguments, keeping the original right observation. *)
From Cancel Require Export Pi.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition specific_call u :=
  VApp (VApp (VApp (VConst F [u]) (VBVar 2)) (VBVar 1)) (VApp C (VBVar 0)).

Local Definition apply3 e m f p := VApp (VApp (VApp e m) f) p.

Local Lemma same_chain x y z : Same x y -> Same y z -> Same x z.
Proof. intros h k a. transitivity (Wh y a); auto. Qed.

Local Lemma three_beta u e m f p :
  Same (apply3 (Positive.bind u e) m f p)
    (vinst0 (vinst (vinst e m 2) f 1) p).
Proof.
  unfold apply3, Positive.bind.
  eapply same_chain; [apply same_app, same_app, same_beta|].
  cbn [vinst0 vinst]. eapply same_chain; [apply same_app, same_beta|].
  cbn [vinst0 vinst]. apply same_beta.
Qed.

Lemma extra_computes u m f p :
  Same (apply3 (Positive.bind u (specific_call u)) m f p) (apply3 (branch u) m f p).
Proof.
  eapply same_chain; [apply three_beta|].
  eapply same_chain; [|apply same_sym, three_beta].
  change (Same
    (VApp (VApp (VApp (VConst F [u]) (vinst (vinst (vliftN 2 0 m) f 1) p 0))
      (vinst (vliftN 1 0 f) p 0)) (VApp C (vliftN 0 0 p)))
    (VApp (vinst (vliftN 1 0 f) p 0) (vliftN 0 0 p))).
  rewrite (@vinst_vliftN_gen m f 1 0 1) by lia.
  rewrite !vinst_vliftN_one, vliftN_zero. apply same_iota.
Qed.

Section Equation.
Context {W : Site}.

(** In a proposition-valued product no argument needs testing. In a
    computational product the decoder itself provides the domain code
    and the code for the fiber at each tested left argument. *)
Lemma mem_under_pi A B f f' g :
  (forall x y, Term W A x y ->
     Mem W (vinst0 B x) (VApp f x) (VApp g y) ->
     Mem W (vinst0 B x) (VApp f' x) (VApp g y)) ->
  Mem W (VForallE A B) f g -> Mem W (VForallE A B) f' g.
Proof.
  intros step H k T D. pose proof (H k T D) as fg.
  inversion D; subst.
  all: try match goal with
    | N : Headless (VForallE _ _) |- _ => exfalso; eapply N; constructor
    | X : Wh (VForallE _ _) _ |- _ => inversion X; subst
    end.
  - match goal with X : Ext _ full |- _ => apply X; exact I end.
  - match goal with
    | X : Ext _ (tested_arrow _ _ _ _),
      DA : GCode _ _ _ _ _,
      DF : forall x, tested _ _ _ x x -> GCode _ _ _ _ _ |- _ =>
      apply X in fg; apply X; intros x y xy;
      pose proof (DF x (test_left (gc_per DA) xy)) as DC;
      apply (mem_ext DC); apply step;
      [split; [apply (mem_ext DA); exact (proj1 xy)|exact (proj2 xy)]|
       apply (mem_ext DC); exact (fg _ _ xy)]
    end.
Qed.

Theorem mem_extra u : vlevel_wf (arity W) u ->
  Mem W (Positive.prod u) (branch u) (branch u) ->
  Mem W (Positive.prod u) (Positive.bind u (specific_call u)) (branch u).
Proof.
  intros wu R.
  assert (eq : eqw W (Positive.bind u (specific_call u)) (branch u) (Positive.prod u)).
  { exact (@VDF_extra model (arity W) (target W) (rule 1 (VLParam 0)) [u]
      (or_introl eq_refl) (Forall_cons u wu (Forall_nil _)) eq_refl). }
  eapply mem_under_pi; [|exact R]. intros m m' M Hm.
  eapply mem_under_pi; [|exact Hm]. intros f f' L Hf.
  eapply mem_under_pi; [|exact Hf]. intros p p' P Hp.
  eapply mem_stable; [apply same_sym, extra_computes| |exact Hp].
  exact (VDF_symm (VDF_appDF
    (VDF_appDF (VDF_appDF eq (VIsDefEq_refl_l (proj2 M))) (VIsDefEq_refl_l (proj2 L)))
    (VIsDefEq_refl_l (proj2 P)))).
Qed.
(** The same open computation also follows syntactically, at any
    universe arity, by substituting the three tested left arguments. *)
Lemma iota_at u m f p : vlevel_wf (arity W) u ->
  eqw W m m (motive u) -> eqw W f f (vinst0 minor m) -> eqw W p p prop ->
  eqw W (VApp (VApp (VApp (VConst F [u]) m) f) (VApp C p)) (VApp f p)
    (VApp m (VApp C p)).
Proof.
  intros w hm hf hp.
  pose proof (VCtxSubstEq_cons_explicit
    (VCtxSubstEq_nil model (arity W) (target W) vsubst_id vsubst_id)
    (tm Focus.known w []) hm) as a.
  pose proof (VCtxSubstEq_cons_explicit a (tminor Focus.known) hf) as b.
  pose proof (VCtxSubstEq_cons_explicit b
    (VHasType_sort model (arity W) _ VLZero I) hp) as s.
  exact (VIsDefEq_substDF Retract.wf (site_wf W) s
    (VIsDefEq_instL (Forall_cons u w (Forall_nil _)) Retract.iota)).
Qed.
End Equation.

Print Assumptions same_chain.
Print Assumptions three_beta.
Print Assumptions extra_computes.
Print Assumptions mem_under_pi.
Print Assumptions mem_extra.
Print Assumptions iota_at.
