(** Typed semantic products at a fixed target context. *)
From Joint Require Export NestWorld.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Term W A := tested W A (Mem W A).
Definition Fiber W A B C j := forall x y,
  Term W A x y -> sortG W j (vinst0 B x) (vinst0 C y).
Definition arrowsG W A B :=
  tested_arrow W A (Mem W A) (fun x => Mem W (vinst0 B x)).

Section Product.
Context {W : Site}.

Lemma term_eq A C i : sw W A C -> sortG W i A C -> Ext (Term W A) (Term W C).
Proof. intros H K; exact (test_ext H (mem_eq K)). Qed.

Lemma fiber_sym i A A' B C j :
  sw W A A' -> sortG W i A A' -> Fiber W A B C j -> Fiber W A' C B j.
Proof.
  intros H D F x y E. apply sortG_sym, F.
  apply test_flip; [exact (mem_per D)|apply (term_eq H D); exact E].
Qed.

Lemma fiber_left i A A' B C j :
  sortG W i A A' -> Fiber W A B C j -> Fiber W A B B j.
Proof.
  intros D F x y E.
  pose proof (test_right (mem_per D) E) as H.
  exact (sortG_trans (F _ _ E) (sortG_sym (F _ _ H))).
Qed.

Lemma arrowsG_per i A B j :
  sortG W i A A -> Fiber W A B B j -> PER (arrowsG W A B).
Proof.
  intros D F. pose proof (mem_per D) as P. constructor.
  - intros f g H x y E.
    eapply per_sym; [exact (mem_per (F _ _ E))|].
    apply (mem_eq (F _ _ E)). apply H. exact (test_flip P E).
  - intros f g h K L x y E.
    eapply per_trans; [exact (mem_per (F _ _ E))|apply K; exact (test_left P E)|].
    apply L; exact E.
  - intros f f' g g' H K M x y E.
    eapply per_wh; [exact (mem_per (F _ _ E))|apply same_app; apply H|
      apply same_app; apply K|apply M; exact E].
Qed.

Lemma arrowsG_ext i A A' B C j :
  sw W A A' -> sortG W i A A' -> Fiber W A B C j ->
  Ext (arrowsG W A B) (arrowsG W A' C).
Proof.
  intros H D F; apply tested_arrow_ext.
  - exact (mem_per D).
  - exact (term_eq H D).
  - intros x E; exact (mem_eq (F _ _ E)).
Qed.

Lemma arrowsG_neutral A B : reflects W (arrowsG W A B).
Proof.
  intros f g H x y [_ E]. apply mem_neutral. exact (mirror_app H E).
Qed.

Lemma arrowsG_prop A B : supp W A B 0 -> Fiber W A B B 0 -> Ext (arrowsG W A B) full.
Proof.
  intros [_ [u [T U]]] F f g; split; [intros; exact I|].
  intros _ x y E. apply (mem_zero (F _ _ E)); [|exact I].
  exists u; split; [|exact U].
  exact (VIsDefEq_inst0 (VEnvWF_closed VEnvWF_empty) T (VIsDefEq_refl_l (proj2 E))).
Qed.

Lemma product_decode i j A B :
  supp W A B j -> sortG W i A A -> Fiber W A B B j ->
  decodeG W (vlevel_imax_nat i j) (VForallE A B) (arrowsG W A B).
Proof.
  intros Z D F. destruct j.
  - eapply gc_prop; [constructor|exact Z|exact (arrowsG_prop Z F)].
  - eapply gc_pi; [constructor|exact Z|exact (mem_code D)| | | | ].
    + intros x E; exact (mem_code (F _ _ E)).
    + apply ext_refl.
    + exact (arrowsG_per D F).
    + apply arrowsG_neutral.
Qed.

Lemma mem_pi i j A B :
  supp W A B j -> sortG W i A A -> Fiber W A B B j ->
  Ext (Mem W (VForallE A B)) (arrowsG W A B).
Proof. intros Z D F. exact (mem_ext (product_decode Z D F)). Qed.

Lemma sortG_pi i j A A' B C :
  sw W A A' -> exten W A B C -> supp W A B j -> supp W A' C j ->
  sortG W i A A' -> Fiber W A B C j ->
  sortG W (vlevel_imax_nat i j) (VForallE A B) (VForallE A' C).
Proof.
  intros H L Z Z' D F. apply sortG_iff. exists (arrowsG W A B).
  split; [exact (product_decode Z (sortG_left D) (fiber_left D F))|].
  split.
  - pose proof (sortG_sym D) as D'.
    eapply gc_ext; [exact (product_decode Z' (sortG_right D)
                            (fiber_left D' (fiber_sym H D F)))|].
    exact (ext_sym (arrowsG_ext H D F)).
  - exact (tracks_pi H L).
Qed.
End Product.

Print Assumptions product_decode.
Print Assumptions sortG_pi.
