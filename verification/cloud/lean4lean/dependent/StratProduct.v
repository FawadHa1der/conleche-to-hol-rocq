(** Genuinely dependent products in the pointed model. *)
From Joint Require Export StratCode.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Fib ls A B C j := forall x y,
  El ls A x y -> univ ls j (vinst0 B x) (vinst0 C y).

Definition funs ls A B :=
  arrows (El ls A) (fun x => El ls (vinst0 B x)).

Section Product.
Context {ls : list nat}.

Lemma fib_sym i A A' B C j :
  univ ls i A A' -> Fib ls A B C j -> Fib ls A' C B j.
Proof.
  intros D F x y E. apply univ_sym, F. eapply per_sym;
    [exact (el_per D)|apply (el_eq D); exact E].
Qed.

Lemma fib_left i A A' B C j :
  univ ls i A A' -> Fib ls A B C j -> Fib ls A B B j.
Proof.
  intros D F x y E.
  pose proof (per_right (el_per D) E) as H.
  exact (univ_trans (F _ _ E) (univ_sym (F _ _ H))).
Qed.

Lemma funs_per i A B j :
  univ ls i A A -> Fib ls A B B j -> PER (funs ls A B).
Proof.
  intros D F. pose proof (el_per D) as P. constructor.
  - intros f g H x y E.
    eapply per_sym; [exact (el_per (F _ _ E))|].
    apply (el_eq (F _ _ E)). apply H. eapply per_sym; eauto.
  - intros f g h K L x y E.
    eapply per_trans; [exact (el_per (F _ _ E))|apply K; exact (per_left P E)|].
    apply L; exact E.
  - intros f f' g g' H K M x y E.
    eapply per_wh; [exact (el_per (F _ _ E))|apply same_app; apply H|
      apply same_app; apply K|apply M; exact E].
Qed.

Lemma funs_ext i A A' B C j :
  univ ls i A A' -> Fib ls A B C j ->
  Ext (funs ls A B) (funs ls A' C).
Proof.
  intros D F; apply arrows_ext.
  - exact (el_per D).
  - exact (el_eq D).
  - intros x E; exact (el_eq (F _ _ E)).
Qed.

Lemma funs_point A A' B C j : Fib ls A B C j ->
  funs ls A B (point (VForallE A B)) (point (VForallE A' C)).
Proof.
  intros F x y E. pose proof (F _ _ E) as X.
  eapply per_wh; [exact (el_per X)|
    apply same_sym; eapply same_point_pi; constructor|
    apply same_sym; eapply same_point_pi; constructor|
    exact (el_point X)].
Qed.

Lemma funs_prop A B j : Fib ls A B B j -> j = 0 -> Ext (funs ls A B) full.
Proof.
  intros F -> f g; split; [intros; exact I|].
  intros _ x y E. apply (el_zero (F _ _ E)); exact I.
Qed.

Lemma product_code i j A B :
  univ ls i A A -> Fib ls A B B j ->
  code ls (vlevel_imax_nat i j) (VForallE A B) (funs ls A B).
Proof.
  intros D F. destruct j.
  - eapply pc_prop; [constructor| |eapply funs_prop; eauto].
    pose proof (F _ _ (el_point D)) as X.
    eapply pc_ext; [exact (el_code X)|exact (el_zero X)].
  - eapply pc_pi; [constructor|exact (el_code D)| | | | ].
    + intros x E; exact (el_code (F _ _ E)).
    + apply ext_refl.
    + exact (funs_per D F).
    + exact (funs_point A F).
Qed.

Lemma el_pi i j A B :
  univ ls i A A -> Fib ls A B B j ->
  Ext (El ls (VForallE A B)) (funs ls A B).
Proof. intros D F. exact (el_ext (product_code D F)). Qed.

Lemma univ_pi i j A A' B C :
  univ ls i A A' -> Fib ls A B C j ->
  univ ls (vlevel_imax_nat i j) (VForallE A B) (VForallE A' C).
Proof.
  intros D F. apply univ_iff. exists (funs ls A B).
  split; [exact (product_code (univ_left D) (fib_left D F))|].
  split.
  - pose proof (univ_sym D) as D'.
    eapply pc_ext; [exact (product_code (univ_right D) (fib_left D' (fib_sym D F)))|].
    exact (ext_sym (funs_ext D F)).
  - split; [exact (funs_point A' F)|apply tag_pi].
Qed.
End Product.

Print Assumptions product_code.
Print Assumptions el_pi.
Print Assumptions univ_pi.
