(** Fundamental theorem of the relative model. *)
From Joint Require Export SepSpineEnv.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Model.
Context {W : Site}.

Lemma sees_sym G e f A : Observes W G e f A -> Observes W G f e A.
Proof.
  intros H s t E. destruct (H _ _ (good_sym E)) as [T [i D]].
  split; [|exists i; apply sortG_sym; exact D].
  apply (mem_eq D). eapply per_sym; [exact (mem_per D)|exact T].
Qed.

Lemma sees_trans G e f g A : Observes W G e f A -> Observes W G f g A -> Observes W G e g A.
Proof.
  intros H K s t E. destruct (K _ _ E) as [T [i D]].
  split; [|exists i; exact D].
  eapply per_trans; [exact (mem_per D)|exact (proj1 (H _ _ (good_left E)))|exact T].
Qed.

Lemma sees_type G A B u s t : Observes W G A B (VSort u) -> Good W G s t ->
  sortG W (evaluates W u) (vsubst s A) (vsubst t B).
Proof. intros H E. apply mem_sort. exact (proj1 (H _ _ E)). Qed.

Lemma sees_left G A B u s t : Observes W G A B (VSort u) -> Good W G s t ->
  sortG W (evaluates W u) (vsubst s A) (vsubst t A).
Proof.
  intros H E.
  exact (sortG_trans (sees_type H E) (sortG_sym (sees_type H (good_right E)))).
Qed.

Lemma sees_conv G e f A B u :
  Observes W G A B (VSort u) -> Observes W G e f A -> Observes W G e f B.
Proof.
  intros D H s t E.
  pose proof (sees_type D (good_left E)) as X.
  split.
  - apply (mem_eq X). exact (proj1 (H _ _ E)).
  - exists (evaluates W u). exact (sortG_trans (sortG_sym X) (sees_type D E)).
Qed.

Lemma sees_fib G A B C u v i s t : Good W G s t ->
  Typed W G A A (VSort u) ->
  sortG W i (vsubst s A) (vsubst t A) ->
  Observes W (A :: G) B C (VSort v) ->
  Fiber W (vsubst s A) (vsubst (vsubst_lift s) B)
    (vsubst (vsubst_lift t) C) (evaluates W v).
Proof.
  intros E J D H x y X. rewrite !vinst_vlift_cons.
  exact (sees_type H (good_cons E J D X)).
Qed.

Lemma sees_pi G A B C D u v :
  Typed W G A C (VSort u) -> Typed W (A :: G) B D (VSort v) ->
  Observes W G A C (VSort u) -> Observes W (A :: G) B D (VSort v) ->
  Observes W G (VForallE A B) (VForallE C D) (VSort (VLIMax u v)).
Proof.
  intros J L H K s t E. split.
  - apply mem_sort. pose proof (VIsDefEq_refl_l J) as JA.
    eapply sortG_pi.
    + exact (substitute_type E J).
    + exists v; exact (transport_body E JA L).
    + exact (supp_left E JA L).
    + exact (supp_right E J L).
    + exact (sees_type H E).
    + exact (sees_fib E JA (sees_left H E) K).
  - exists (S (evaluates W (VLIMax u v))). apply sortG_intro; reflexivity.
Qed.

Lemma sees_lam G A C B e f u v :
  Typed W G A C (VSort u) -> Typed W (A :: G) B B (VSort v) ->
  Observes W G A C (VSort u) -> Observes W (A :: G) B B (VSort v) ->
  Observes W (A :: G) e f B ->
  Observes W G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros J M H K L s t E.
  pose proof (VIsDefEq_refl_l J) as JA.
  pose proof (sees_left H E) as D.
  pose proof (sees_fib E JA D K) as F.
  split.
  - apply (mem_pi (supp_left E JA M) (sortG_left D) (fiber_left D F)).
    intros x y X. cbn [vsubst].
    eapply per_wh; [exact (mem_per (F _ _ X))|
      apply same_sym; apply same_beta|apply same_sym; apply same_beta|].
    rewrite !vinst_vlift_cons. exact (proj1 (L _ _ (good_cons E JA D X))).
  - exists (evaluates W (VLIMax u v)).
    exact (sees_type (sees_pi JA M (sees_trans H (sees_sym H)) K) E).
Qed.

Lemma sees_app G A B f g a b u v :
  Typed W G A A (VSort u) -> Typed W (A :: G) B B (VSort v) ->
  Typed W G a b A ->
  Observes W G A A (VSort u) -> Observes W (A :: G) B B (VSort v) ->
  Observes W G f g (VForallE A B) -> Observes W G a b A ->
  Observes W G (vinst0 B a) (vinst0 B b) (VSort v) ->
  Observes W G (VApp f a) (VApp g b) (vinst0 B a).
Proof.
  intros TD TF TX H K L N M s t E.
  pose proof (sees_type H E) as D.
  pose proof (sees_fib E TD D K) as F.
  split; [|eexists; exact (sees_left M E)].
  pose proof (proj1 (L _ _ E)) as R.
  apply (mem_pi (supp_left E TD TF) (sortG_left D) (fiber_left D F)) in R.
  rewrite vsubst_vinst.
  exact (R _ _ (conj (proj1 (N _ _ E)) (substitute E TX))).
Qed.

Lemma sees_beta G A B e x :
  Observes W G (vinst0 e x) (vinst0 e x) (vinst0 B x) ->
  Observes W G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x).
Proof.
  intros H s t E. destruct (H _ _ E) as [R [i D]]. split; [|exists i; exact D].
  eapply per_wh; [exact (mem_per D)| |apply same_refl|exact R].
  rewrite vsubst_vinst. apply same_sym; apply same_beta.
Qed.

Lemma sees_eta G A B e u v :
  Typed W G A A (VSort u) -> Typed W (A :: G) B B (VSort v) ->
  Observes W G A A (VSort u) -> Observes W (A :: G) B B (VSort v) ->
  Observes W G e e (VForallE A B) ->
  Observes W G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros TD TK H K L s t E.
  pose proof (sees_type H E) as D.
  pose proof (sees_fib E TD D K) as F.
  pose proof (mem_pi (supp_left E TD TK) (sortG_left D) (fiber_left D F)) as X.
  destruct (L _ _ E) as [R Y]. split; [|exact Y].
  apply X in R. apply X. intros x y Z.
  eapply per_wh; [exact (mem_per (F _ _ Z))| |apply same_refl|exact (R x y Z)].
  cbn [vsubst]. rewrite vlift_vsubst_lift. apply same_sym.
  pose proof (same_beta (vsubst s A) (VApp (vlift (vsubst s e)) (VBVar 0)) x) as WhBeta.
  unfold vinst0 in WhBeta. cbn [vinst] in WhBeta.
  unfold vlift in WhBeta. rewrite vinst_vliftN_one in WhBeta. assert (Q : vinstVar 0 x 0 = x) by (change (vliftN 0 0 x = x); apply vliftN_zero).
  rewrite Q in WhBeta. exact WhBeta.
Qed.

Lemma sees_irrelevant G p e f :
  Typed W G p p (VSort VLZero) ->
  Observes W G p p (VSort VLZero) -> Observes W G e f p.
Proof.
  intros J D s t E. pose proof (sees_type D E) as X.
  split; [|exists 0; exact X]. apply (mem_zero X); [|exact I].
  exists VLZero; split; [exact (substitute (good_left E) J)|reflexivity].
Qed.

Lemma sees_sort G l l' : vlevel_equiv l l' ->
  Observes W G (VSort l) (VSort l') (VSort (VLSucc l)).
Proof.
  intros H s t E. split.
  - apply mem_sort. apply sortG_intro; apply H.
  - exists (S (evaluates W (VLSucc l))). apply sortG_intro; reflexivity.
Qed.

Theorem interpret_strong G e f A :
  VIsDefEqStrong venv_empty (arity W) G e f A -> Observes W G e f A.
Proof.
  intros H. induction H.
  - eapply good_lookup; eassumption.
  - apply sees_sym; assumption.
  - eapply sees_trans; eassumption.
  - apply sees_sort; assumption.
  - discriminate.
  - eapply sees_app; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|apply VIsDefEqStrong_defeq; eassumption
    |eassumption|eassumption|eassumption|eassumption|eassumption].
  - eapply sees_lam; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|eassumption|eassumption|eassumption].
  - eapply sees_pi; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|eassumption|eassumption].
  - eapply sees_conv; eassumption.
  - apply sees_beta; assumption.
  - eapply sees_eta; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|eassumption|eassumption|eassumption].
  - apply sees_irrelevant; [apply VIsDefEqStrong_defeq; assumption|assumption].
  - exact (False_rect _ H).
Qed.
End Model.

Print Assumptions interpret_strong.
