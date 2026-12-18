(** The corresponding unmodified ConLeche judgment. This isolates the
    precise syntactic obstruction, independently of the executable knot. *)
From Stdlib Require Import List.
From ConLeche Require Import Syntax LevelCompare Kernel.
From Joint Require Import RelationalProbe.
Import ListNotations UniverseCompare.
Unset Implicit Arguments.

Definition kernel_binder (u v : Level) :=
  ELam (ESort v) (EApp (ELam (ESort u) (EBVar 0)) (EBVar 0)).

Local Lemma variable_type E G v T :
  Infer E (ESort v :: G) (EBVar 0) T -> T = ESort v.
Proof.
  intro h. inversion h; subst.
  match goal with
  | hz : nth_error _ _ = Some _ |- _ => cbn in hz; inversion hz; reflexivity
  end.
Qed.

Lemma binder_requires_conversion E G u v T :
  Infer E G (kernel_binder u v) T ->
  DefEq E (ESort v :: G) (ESort v) (ESort u).
Proof.
  unfold kernel_binder. intro h. inversion h; subst.
  match goal with
  | hb : Infer _ _ (EApp _ _) _ |- _ => inversion hb; subst
  end.
  match goal with
  | hf : Infer _ _ (ELam _ (EBVar 0)) ?tf, hr : Red _ _ ?tf (EForall _ _),
    ha : Infer _ _ (EBVar 0) ?ta |- _ =>
    destruct (pi_of_lam _ _ _ _ _ hf) as [C hc]; subst tf;
    pose proof (rigid_red _ _ _ _ hr I) as he; inversion he; subst;
    pose proof (variable_type _ _ _ _ ha); subst ta
  end. assumption.
Qed.

Theorem kernel_binder_iff E G u v :
  (exists T, Infer E G (kernel_binder u v) T) <->
  acceptEquiv v u = true \/ acceptEquiv u v = true.
Proof.
  rewrite <- (defeq_sorts_iff E (ESort v :: G)).
  split.
  - intros [T h]. exact (binder_requires_conversion _ _ _ _ _ h).
  - intro h. exists (EForall (ESort v) (ESort u)).
    exact (@Infer_lam E G (ESort v) _ (ESort (LSucc v)) (ESort u) (LSucc v)
      (@Infer_sort E G v) (@Red_refl E G _)
      (@Infer_app E (ESort v :: G) (ELam (ESort u) (EBVar 0)) (EBVar 0)
        (EForall (ESort u) (ESort u)) (ESort u) (ESort u) (ESort v)
        (@Infer_lam E (ESort v :: G) (ESort u) (EBVar 0) (ESort (LSucc u))
          (ESort u) (LSucc u) (@Infer_sort E _ u) (@Red_refl E _ _)
          (@Infer_bvar E (ESort u :: ESort v :: G) 0 (ESort u) eq_refl))
        (@Red_refl E _ _) (@Infer_bvar E (ESort v :: G) 0 (ESort v) eq_refl) h)).
Qed.

Theorem kernel_binder_sound E G u v :
  (exists T, Infer E G (kernel_binder u v) T) ->
  forall rho, Level_eval rho u = Level_eval rho v.
Proof.
  rewrite kernel_binder_iff. intros [h|h] rho.
  - symmetry. exact (acceptEquiv_sound _ _ _ h).
  - exact (acceptEquiv_sound _ _ _ h).
Qed.

Print Assumptions binder_requires_conversion.
Print Assumptions kernel_binder_iff.
Print Assumptions kernel_binder_sound.
