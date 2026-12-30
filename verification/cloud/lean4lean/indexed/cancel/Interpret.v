(** Open interpretation in the positive singleton. Expansion of the
    semantic relation requires a typed change of representative at
    exactly the same fiber. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From Cancel Require Export Env.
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

(** Beta on both sides of a lambda comparison. The right-hand binder
    and argument may have different annotations. Transport around the
    square via the two endpoints of the same application congruence,
    keeping all equalities at the fiber over x. *)
Lemma lam_square G A C B e f u i s t x y :
  Good W G s t -> Typed W G A C (VSort u) -> Typed W (A::G) e f B ->
  sortG W i (vsubst s A) (vsubst t A) -> Term W (vsubst s A) x y ->
  let T := vinst0 (vsubst (vsubst_lift s) B) x in
  eqw W (vinst0 (vsubst (vsubst_lift s) e) x)
    (VApp (vsubst s (VLam A e)) x) T /\
  eqw W (vinst0 (vsubst (vsubst_lift t) f) y)
    (VApp (vsubst t (VLam C f)) y) T.
Proof.
  intros E J L D X T. pose proof (VIsDefEq_refl_l J) as JA.
  pose proof (VDF_symm (VDF_beta (VIsDefEq_refl_l (transport_term E JA L))
    (VIsDefEq_refl_l (proj2 X)))) as left.
  pose proof (VDF_appDF (substitute E (VDF_lamDF J L)) (proj2 X)) as top.
  split; [exact left|].
  unfold T. rewrite !vinst_vlift_cons.
  refine (VDF_trans (VDF_symm (substitute (good_cons E JA D X) L)) _).
  rewrite <- !vinst_vlift_cons. exact (VDF_trans left top).
Qed.

Lemma sees_lam G A C B e f u v :
  Typed W G A C (VSort u) -> Typed W (A :: G) B B (VSort v) ->
  Typed W (A :: G) e f B ->
  Observes W G A C (VSort u) -> Observes W (A :: G) B B (VSort v) ->
  Observes W (A :: G) e f B ->
  Observes W G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros J M T H K L s t E.
  pose proof (VIsDefEq_refl_l J) as JA.
  pose proof (sees_left H E) as D.
  pose proof (sees_fib E JA D K) as F.
  split.
  - apply (mem_pi (supp_left E JA M) (sortG_left D) (fiber_left D F)).
    intros x y X. destruct (lam_square E J T D X) as [left right].
    pose proof (mem_per (F _ _ X)) as P.
    eapply mem_stable; [|exact left|].
    + apply same_sym; apply same_beta.
    + eapply per_sym; [exact P|]. eapply mem_stable; [|exact right|].
      * apply same_sym; apply same_beta.
      * eapply per_sym; [exact P|]. rewrite !vinst_vlift_cons.
        exact (proj1 (L _ _ (good_cons E JA D X))).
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
  Typed W G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x) ->
  Observes W G (vinst0 e x) (vinst0 e x) (vinst0 B x) ->
  Observes W G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x).
Proof.
  intros J H s t E. destruct (H _ _ E) as [R [i D]]. split; [|exists i; exact D].
  eapply mem_stable; [|exact (VDF_symm (substitute (good_left E) J))|exact R].
  rewrite vsubst_vinst. apply same_sym; apply same_beta.
Qed.

Lemma sees_eta G A B e u v :
  Typed W G A A (VSort u) -> Typed W (A :: G) B B (VSort v) ->
  Typed W G e e (VForallE A B) ->
  Observes W G A A (VSort u) -> Observes W (A :: G) B B (VSort v) ->
  Observes W G e e (VForallE A B) ->
  Observes W G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros TD TK J H K L s t E.
  pose proof (sees_type H E) as D.
  pose proof (sees_fib E TD D K) as F.
  pose proof (mem_pi (supp_left E TD TK) (sortG_left D) (fiber_left D F)) as X.
  destruct (L _ _ E) as [R Y]. split; [|exact Y].
  apply X in R. apply X. intros x y Z.
  pose proof (substitute (good_left E) (VDF_eta J)) as eta.
  eapply mem_stable; [|exact (VDF_symm (VDF_appDF eta (VIsDefEq_refl_l (proj2 Z))))|exact (R x y Z)].
  cbn [vsubst]. rewrite vlift_vsubst_lift. apply same_sym.
  pose proof (same_beta (vsubst s A) (VApp (vlift (vsubst s e)) (VBVar 0)) x) as WhBeta.
  unfold vinst0 in WhBeta. cbn [vinst] in WhBeta.
  unfold vlift in WhBeta. rewrite vinst_vliftN_one in WhBeta. assert (Q : vinstVar 0 x 0 = x) by (change (vliftN 0 0 x = x); apply vliftN_zero).
  rewrite Q in WhBeta. exact WhBeta.
Qed.

Lemma sees_irrelevant G p e f :
  Observes W G p p (VSort VLZero) -> Observes W G e f p.
Proof.
  intros D s t E. pose proof (sees_type D E) as X.
  split; [apply (mem_zero X); exact I|exists 0; exact X].
Qed.

Lemma sees_sort G l l' : vlevel_equiv l l' ->
  Observes W G (VSort l) (VSort l') (VSort (VLSucc l)).
Proof.
  intros H s t E. split.
  - apply mem_sort. apply sortG_intro; apply H.
  - exists (S (evaluates W (VLSucc l))). apply sortG_intro; reflexivity.
Qed.

End Model.

Print Assumptions sees_sym.
Print Assumptions sees_trans.
Print Assumptions sees_type.
Print Assumptions sees_left.
Print Assumptions sees_conv.
Print Assumptions sees_fib.
Print Assumptions sees_pi.
Print Assumptions lam_square.
Print Assumptions sees_lam.
Print Assumptions sees_app.
Print Assumptions sees_beta.
Print Assumptions sees_eta.
Print Assumptions sees_irrelevant.
Print Assumptions sees_sort.
