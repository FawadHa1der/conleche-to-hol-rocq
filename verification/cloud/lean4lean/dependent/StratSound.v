(** Fundamental theorem for arbitrary open strong equality derivations. *)
From Joint Require Export StratProduct.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Semantics.
Variable ls : list nat.

Fixpoint Env (G : list VExpr) (s t : VSubst) : Prop :=
  match G with
  | [] => True
  | A :: G' =>
    let a := vsubst_tail s in
    let b := vsubst_tail t in
    Env G' a b /\
    (exists i, univ ls i (vsubst a A) (vsubst b A)) /\
    El ls (vsubst a A) (s 0) (t 0)
  end.

Definition Valid G e f A := forall s t, Env G s t ->
  El ls (vsubst s A) (vsubst s e) (vsubst t f) /\
  exists i, univ ls i (vsubst s A) (vsubst t A).

Lemma env_cons G s t A x y i : Env G s t ->
  univ ls i (vsubst s A) (vsubst t A) ->
  El ls (vsubst s A) x y ->
  Env (A :: G) (vsubst_cons s x) (vsubst_cons t y).
Proof. intros E D T. split; [exact E|]. split; [exists i; exact D|exact T]. Qed.

Lemma env_sym G s t : Env G s t -> Env G t s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (univ_sym D)|].
  apply (el_eq D). eapply per_sym; [exact (el_per D)|exact T].
Qed.

Lemma env_left G s t : Env G s t -> Env G s s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (univ_left D)|exact (per_left (el_per D) T)].
Qed.

Lemma env_right G s t : Env G s t -> Env G t t.
Proof. intros E; exact (env_left (env_sym E)). Qed.

Lemma env_lookup G i A : VLookup G i A -> Valid G (VBVar i) (VBVar i) A.
Proof.
  intros H. induction H; intros s t [E [D T]]; rewrite !vlift_vsubst.
  - split; assumption.
  - exact (IHVLookup _ _ E).
Qed.

Lemma valid_sym G e f A : Valid G e f A -> Valid G f e A.
Proof.
  intros H s t E. destruct (H _ _ (env_sym E)) as [T [i D]].
  split; [|exists i; apply univ_sym; exact D].
  apply (el_eq D). eapply per_sym; [exact (el_per D)|exact T].
Qed.

Lemma valid_trans G e f g A : Valid G e f A -> Valid G f g A -> Valid G e g A.
Proof.
  intros H K s t E. destruct (K _ _ E) as [T [i D]].
  split; [|exists i; exact D].
  eapply per_trans; [exact (el_per D)|exact (proj1 (H _ _ (env_left E)))|exact T].
Qed.

Lemma valid_type G A B u s t : Valid G A B (VSort u) -> Env G s t ->
  univ ls (vlevel_eval ls u) (vsubst s A) (vsubst t B).
Proof. intros H E. apply el_sort. exact (proj1 (H _ _ E)). Qed.

Lemma valid_left G A B u s t : Valid G A B (VSort u) -> Env G s t ->
  univ ls (vlevel_eval ls u) (vsubst s A) (vsubst t A).
Proof.
  intros H E.
  exact (univ_trans (valid_type H E) (univ_sym (valid_type H (env_right E)))).
Qed.

Lemma valid_conv G e f A B u :
  Valid G A B (VSort u) -> Valid G e f A -> Valid G e f B.
Proof.
  intros D H s t E.
  pose proof (valid_type D (env_left E)) as X.
  split.
  - apply (el_eq X). exact (proj1 (H _ _ E)).
  - exists (vlevel_eval ls u). exact (univ_trans (univ_sym X) (valid_type D E)).
Qed.

Lemma valid_fib G A B C u i s t : Env G s t ->
  univ ls i (vsubst s A) (vsubst t A) ->
  Valid (A :: G) B C (VSort u) ->
  Fib ls (vsubst s A) (vsubst (vsubst_lift s) B)
    (vsubst (vsubst_lift t) C) (vlevel_eval ls u).
Proof.
  intros E D H x y X. rewrite !vinst_vlift_cons.
  exact (valid_type H (env_cons E D X)).
Qed.

Lemma valid_pi G A B C D u v :
  Valid G A C (VSort u) -> Valid (A :: G) B D (VSort v) ->
  Valid G (VForallE A B) (VForallE C D) (VSort (VLIMax u v)).
Proof.
  intros H K s t E. split.
  - apply el_sort. exact (univ_pi (valid_type H E) (valid_fib E (valid_left H E) K)).
  - exists (S (vlevel_eval ls (VLIMax u v))). apply sort_univ; reflexivity.
Qed.

Lemma valid_lam G A C B e f u v :
  Valid G A C (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid (A :: G) e f B ->
  Valid G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros H K L s t E.
  pose proof (valid_left H E) as D.
  pose proof (valid_fib E D K) as F.
  split; [|eexists; exact (univ_pi D F)].
  apply (el_pi (univ_left D) (fib_left D F)).
  intros x y X. cbn [vsubst].
  eapply per_wh; [exact (el_per (F _ _ X))|
    apply same_sym; apply same_beta|apply same_sym; apply same_beta|].
  rewrite !vinst_vlift_cons. exact (proj1 (L _ _ (env_cons E D X))).
Qed.

Lemma valid_app G A B f g a b u v :
  Valid G A A (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid G f g (VForallE A B) -> Valid G a b A ->
  Valid G (vinst0 B a) (vinst0 B b) (VSort v) ->
  Valid G (VApp f a) (VApp g b) (vinst0 B a).
Proof.
  intros H K L N M s t E.
  pose proof (valid_type H E) as D.
  pose proof (valid_fib E D K) as F.
  split; [|eexists; exact (valid_left M E)].
  pose proof (proj1 (L _ _ E)) as R.
  apply (el_pi (univ_left D) (fib_left D F)) in R.
  rewrite vsubst_vinst.
  exact (R _ _ (proj1 (N _ _ E))).
Qed.

Lemma valid_beta G A B e x :
  Valid G (vinst0 e x) (vinst0 e x) (vinst0 B x) ->
  Valid G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x).
Proof.
  intros H s t E. destruct (H _ _ E) as [R [i D]]. split; [|exists i; exact D].
  eapply per_wh; [exact (el_per D)| |apply same_refl|exact R].
  rewrite vsubst_vinst. apply same_sym; apply same_beta.
Qed.

Lemma valid_eta G A B e u v :
  Valid G A A (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid G e e (VForallE A B) ->
  Valid G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros H K L s t E.
  pose proof (valid_type H E) as D.
  pose proof (valid_fib E D K) as F.
  pose proof (el_pi (univ_left D) (fib_left D F)) as X.
  destruct (L _ _ E) as [R Y]. split; [|exact Y].
  apply X in R. apply X. intros x y Z.
  eapply per_wh; [exact (el_per (F _ _ Z))| |apply same_refl|exact (R x y Z)].
  cbn [vsubst]. rewrite vlift_vsubst_lift. apply same_sym.
  pose proof (same_beta (vsubst s A) (VApp (vlift (vsubst s e)) (VBVar 0)) x) as W.
  unfold vinst0 in W. cbn [vinst] in W.
  unfold vlift in W. rewrite vinst_vliftN_one in W. assert (Q : vinstVar 0 x 0 = x) by (change (vliftN 0 0 x = x); apply vliftN_zero).
  rewrite Q in W. exact W.
Qed.

Lemma valid_irrelevant G p e f :
  Valid G p p (VSort VLZero) -> Valid G e f p.
Proof.
  intros D s t E. pose proof (valid_type D E) as X.
  split; [apply (el_zero X); exact I|exists 0; exact X].
Qed.

Lemma valid_sort G l l' : vlevel_equiv l l' ->
  Valid G (VSort l) (VSort l') (VSort (VLSucc l)).
Proof.
  intros H s t E. split.
  - apply el_sort. apply sort_univ; apply H.
  - exists (S (vlevel_eval ls (VLSucc l))). apply sort_univ; reflexivity.
Qed.

Theorem sound_strong U G e f A :
  VIsDefEqStrong venv_empty U G e f A -> Valid G e f A.
Proof.
  intros H. induction H.
  - eapply env_lookup; eassumption.
  - apply valid_sym; assumption.
  - eapply valid_trans; eassumption.
  - apply valid_sort; assumption.
  - discriminate.
  - eapply valid_app; eassumption.
  - eapply valid_lam; eassumption.
  - eapply valid_pi; eassumption.
  - eapply valid_conv; eassumption.
  - apply valid_beta; assumption.
  - eapply valid_eta; eassumption.
  - apply valid_irrelevant; assumption.
  - exact (False_rect _ H).
Qed.

End Semantics.

Print Assumptions sound_strong.
