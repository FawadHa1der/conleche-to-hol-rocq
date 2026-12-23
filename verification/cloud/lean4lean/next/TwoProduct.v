(** Dependent products in the rank-sensitive model. *)
From Joint Require Export TwoCode.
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
  univ ls i A A -> Fib ls A B B j -> PER ls (funs ls A B).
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
  intros D F; eapply arrows_ext.
  - exact (el_per D).
  - exact (el_eq D).
  - intros x E; exact (el_eq (F _ _ E)).
Qed.

(** The rank comes from a single sample, even if the domain has
    greater rank than the product (the impredicative case). *)
Lemma shape_pi i j A B :
  univ ls i A A -> Fib ls A B B j ->
  Shape ls (VForallE A B) (vlevel_imax_nat i j).
Proof.
  intros D F. exists (HPi A B). split; [constructor|].
  destruct (pc_shape (el_code D)) as [h [w r]].
  destruct (pc_shape (el_code (F _ _ (el_point D)))) as [g [u s]].
  destruct j; cbn [vlevel_imax_nat].
  - eapply rank_prop; eassumption.
  - eapply rank_pi; eassumption.
Qed.

(** From rank two on, points of products are actual sections. *)
Lemma funs_point i j A A' B C :
  univ ls i A A' -> Fib ls A B C j -> 2 <= vlevel_imax_nat i j ->
  funs ls A B (point (VForallE A B)) (point (VForallE A' C)).
Proof.
  intros D F high x y E. pose proof (F _ _ E) as X.
  pose proof (shape_pi (univ_left D) (fib_left D F)) as L.
  pose proof (shape_pi (univ_right D) (fib_left (univ_sym D) (fib_sym D F))) as R.
  eapply per_wh; [exact (el_per X)|
    apply same_sym; eapply same_point_pi; [constructor|exact L|exact high]|
    apply same_sym; eapply same_point_pi; [constructor|exact R|exact high]|
    exact (el_point X)].
Qed.

Lemma product_code i j A B :
  univ ls i A A -> Fib ls A B B j -> 2 <= vlevel_imax_nat i j ->
  code ls (vlevel_imax_nat i j) (VForallE A B) (funs ls A B).
Proof.
  intros D F high. destruct j; [inversion high|].
  eapply pc_pi; [constructor|exact (el_code D)| | | | |exact high].
  - intros x E; exact (el_code (F _ _ E)).
  - apply ext_refl.
  - exact (funs_per D F).
  - exact (funs_point D F high).
Qed.

Lemma el_pi i j A B :
  univ ls i A A -> Fib ls A B B j -> 2 <= vlevel_imax_nat i j ->
  Ext (El ls (VForallE A B)) (funs ls A B).
Proof. intros D F high. exact (el_ext (product_code D F high)). Qed.

Lemma univ_pi i j A A' B C :
  univ ls i A A' -> Fib ls A B C j ->
  univ ls (vlevel_imax_nat i j) (VForallE A B) (VForallE A' C).
Proof.
  intros D F.
  pose proof (fib_left D F) as L.
  pose proof (fib_left (univ_sym D) (fib_sym D F)) as R.
  destruct (Nat.le_gt_cases 2 (vlevel_imax_nat i j)) as [high|small].
  - apply univ_iff. exists (funs ls A B).
    split; [exact (product_code (univ_left D) L high)|].
    split.
    + eapply pc_ext; [exact (product_code (univ_right D) R high)|].
      exact (ext_sym (funs_ext D F)).
    + split; [exact (funs_point D F high)|apply tag_pi].
  - apply low_univ; [lia|exact (shape_pi (univ_left D) L)|exact (shape_pi (univ_right D) R)].
Qed.

(** Rank zero imposes no constraint. Rank one requires a low realizer,
    which stays low under application even to unrelated arguments. *)
Lemma el_pi_out i j A B f g :
  univ ls i A A -> Fib ls A B B j ->
  El ls (VForallE A B) f g -> funs ls A B f g.
Proof.
  intros D F E.
  destruct (Nat.le_gt_cases 2 (vlevel_imax_nat i j)) as [high|small].
  - apply (el_pi D F high). exact E.
  - intros x y X. pose proof (F _ _ X) as C.
    destruct j; [apply (el_zero C); exact I|].
    pose proof (univ_pi D F) as P.
    cbn [vlevel_imax_nat] in P, small.
    assert (j = 0) by lia. subst j.
    replace (Nat.max i 1) with 1 in P by lia.
    destruct (proj1 (el_one P _ _) E) as [L R].
    apply (el_one C). split; apply low_app; assumption.
Qed.

Lemma el_pi_in i j A B f g :
  univ ls i A A -> Fib ls A B B j ->
  (vlevel_imax_nat i j = 1 -> low ls f /\ low ls g) ->
  funs ls A B f g -> El ls (VForallE A B) f g.
Proof.
  intros D F L H.
  destruct (Nat.le_gt_cases 2 (vlevel_imax_nat i j)) as [high|small].
  - apply (el_pi D F high). exact H.
  - pose proof (univ_pi D F) as P.
    destruct (vlevel_imax_nat i j) as [|[|k]].
    + apply (el_zero P). exact I.
    + apply (el_one P). apply L. reflexivity.
    + lia.
Qed.

(** The extra premise of [el_pi_in] is essential on unrestricted machine
    realizers. Every rank-one product itself witnesses failure of the
    converse to [el_pi_out]. Its head makes every application a low atom,
    but its own rank excludes it from the decoded relation. This does not
    assert that the witness is typable at its own type in the source. *)
Lemma rank_one_strict i j A B :
  univ ls i A A -> Fib ls A B B j -> vlevel_imax_nat i j = 1 ->
  let P := VForallE A B in funs ls A B P P /\ ~ El ls P P P.
Proof.
  intros D F one P.
  assert (j = 1) by (destruct j; cbn [vlevel_imax_nat] in one; lia).
  subst j. split.
  - intros x y X. apply (el_one (F _ _ X)).
    split; exists (HAtom 0); split; [eapply wh_inert| |eapply wh_inert|]; constructor.
  - pose proof (univ_pi D F) as U. rewrite one in U.
    intro E. destruct (proj1 (el_one U _ _) E) as [L _].
    pose proof (shape_unique (pc_shape (el_code U)) L) as bad. discriminate.
Qed.
End Product.

Print Assumptions fib_sym.
Print Assumptions fib_left.
Print Assumptions funs_per.
Print Assumptions funs_ext.
Print Assumptions shape_pi.
Print Assumptions funs_point.
Print Assumptions product_code.
Print Assumptions el_pi.
Print Assumptions univ_pi.
Print Assumptions el_pi_out.
Print Assumptions el_pi_in.
Print Assumptions rank_one_strict.
