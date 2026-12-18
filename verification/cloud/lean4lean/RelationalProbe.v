(** Structural diagnosis of the relational ConLeche kernel.
    This file reasons directly about the mutually defined judgments.
    It does not infer non-derivability from a failed executable check. *)
From Stdlib Require Import List.
From ConLeche Require Import Syntax LevelCompare Kernel.
From Joint Require Import UniverseBridge.
Import UniverseCompare ListNotations.

Definition rigid_head e : Prop :=
  match e with ESort _ | EForall _ _ => True | _ => False end.

Lemma rigid_red E G e t :
  Red E G e t -> rigid_head e -> t = e.
Proof.
  intro h. induction h; intro hr; try contradiction.
  - reflexivity.
  - specialize (IHh1 hr). subst. now apply IHh2.
Qed.

Lemma sort_type E G u t :
  Infer E G (ESort u) t -> t = ESort (LSucc u).
Proof. intro h; inversion h; reflexivity. Qed.

Lemma pi_of_lam E G A b t :
  Infer E G (ELam A b) t -> exists B, t = EForall A B.
Proof. intro h; inversion h; subst; eexists; reflexivity. Qed.

Lemma sort_not_proof E G u t tt w :
  Infer E G (ESort u) t -> Infer E G t tt ->
  Red E G tt (ESort w) -> acceptEquiv w LZero = true -> False.
Proof.
  intros h ht hr ha.
  pose proof (sort_type _ _ _ _ h). subst t.
  pose proof (sort_type _ _ _ _ ht). subst tt.
  pose proof (rigid_red _ _ _ _ hr I) as hw.
  injection hw as hw. subst w.
  pose proof (acceptEquiv_sound _ _ (fun _ => 0) ha). discriminate.
Qed.

Definition sort_constraint a b : Prop :=
  match a, b with
  | ESort u, ESort v => acceptEquiv u v = true \/ acceptEquiv v u = true
  | _, _ => True
  end.

Lemma defeq_constraint E G a b :
  DefEq E G a b -> sort_constraint a b.
Proof.
  intro h. induction h; try exact I.
  - destruct a; try exact I.
    left. apply acceptEquiv_true. apply isEquiv_refl.
  - destruct a, b; try exact I.
    destruct IHh; [right | left]; assumption.
  - destruct a; try exact I.
    match goal with
    | hr : Red _ _ (ESort _) ?x |- _ =>
        pose proof (rigid_red _ _ _ _ hr I); subst x
    end. exact IHh.
  - left. assumption.
  - destruct a; try exact I. exfalso. eapply sort_not_proof; eassumption.
Qed.

(** In particular, chains of reductions, symmetry and proof irrelevance
    cannot recover a missing comparison between two sorts. *)
Theorem defeq_sorts_iff E G u v :
  DefEq E G (ESort u) (ESort v) <->
  acceptEquiv u v = true \/ acceptEquiv v u = true.
Proof.
  split.
  - exact (defeq_constraint _ _ _ _).
  - intros [h|h]; [|apply DefEq_symm]; apply DefEq_sort; exact h.
Qed.

Definition kernel_identity (p d : Level) :=
  EApp (ELam (ESort d) (EBVar 0)) (ESort p).

Lemma identity_requires_conversion E G p d T :
  Infer E G (kernel_identity p d) T ->
  DefEq E G (ESort (LSucc p)) (ESort d).
Proof.
  unfold kernel_identity. intro h. inversion h; subst.
  match goal with
  | hf : Infer _ _ (ELam _ _) ?tf, hr : Red _ _ ?tf (EForall _ _),
    ha : Infer _ _ (ESort _) ?ta |- _ =>
    destruct (pi_of_lam _ _ _ _ _ hf) as [C hc]; subst tf;
    pose proof (rigid_red _ _ _ _ hr I) as he; inversion he; subst;
    pose proof (sort_type _ _ _ _ ha); subst ta
  end. assumption.
Qed.

Theorem kernel_identity_iff E G p d :
  (exists T, Infer E G (kernel_identity p d) T) <->
  acceptEquiv (LSucc p) d = true \/ acceptEquiv d (LSucc p) = true.
Proof.
  rewrite <- (defeq_sorts_iff E G).
  split.
  - intros [T h]. exact (identity_requires_conversion _ _ _ _ _ h).
  - intro h. exists (ESort d).
    exact (@Infer_app E G (ELam (ESort d) (EBVar 0)) (ESort p)
      (EForall (ESort d) (ESort d)) (ESort d) (ESort d) (ESort (LSucc p))
      (@Infer_lam E G (ESort d) (EBVar 0) (ESort (LSucc d)) (ESort d)
        (LSucc d) (@Infer_sort E G d) (@Red_refl E G _)
        (@Infer_bvar E (ESort d :: G) 0 (ESort d) eq_refl))
      (@Red_refl E G _) (@Infer_sort E G p) h).
Qed.

Corollary kernel_identity_separation E G T :
  ~ Infer E G (kernel_identity (LParam (key 0)) (con right_level)) T.
Proof.
  intro h.
  pose proof (proj1 (kernel_identity_iff E G _ _) (ex_intro _ T h)) as [h1|h2];
    discriminate.
Qed.

Print Assumptions defeq_sorts_iff.
Print Assumptions kernel_identity_iff.
Print Assumptions kernel_identity_separation.
