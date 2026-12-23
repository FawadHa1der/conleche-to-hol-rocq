(** Assignments give graph meanings to all de Bruijn indices. We
    compare values by membership throughout, so substitution requires
    neither functional nor propositional extensionality. *)
From Stdlib Require Export List Arith Lia.
From LeanPort Require Export SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
From Joint Require Export SparseGraph SparseUniverse.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Assignment := nat -> Val.
Definition push (s : Assignment) (x : Val) : Assignment :=
  fun i => match i with 0 => x | S j => s j end.
Definition tail (s : Assignment) : Assignment := fun i => s (S i).

Definition grows (s t : Assignment) := forall i, sub (s i) (t i).
Lemma push_grows s t x y : grows s t -> sub x y -> grows (push s x) (push t y).
Proof. intros H K [|i]; [exact K|apply H]. Qed.

(** The shape of the monotonicity obligations is the same for both
    binders. Here an extensionality hypothesis on all inputs is useful
    for raw structural lemmas, before any typing derivation is given. *)
Definition binder_mono (op : Val -> (Val -> Val) -> Val) :=
  forall A A' (b b' : Val -> Val), sub A A' ->
    (forall x y, sub x y -> sub (b x) (b' y)) ->
    sub (op A b) (op A' b').

Lemma binder_eq op A A' b c :
  binder_mono op -> eqv A A' -> monotone b -> monotone c ->
  (forall x, eqv (b x) (c x)) -> eqv (op A b) (op A' c).
Proof.
  intros M E L R H t. split.
  - apply M; [intros u; apply E|].
    intros x y le u z. apply H. exact (L _ _ le _ z).
  - apply M; [intros u; apply E|].
    intros x y le u z. apply H. exact (R _ _ le _ z).
Qed.


Section Evaluation.
Variable n : nat.
Variable ls : list nat.

Fixpoint eval (s : Assignment) (e : VExpr) : Val :=
  match e with
  | VBVar i => s i
  | VSort u => U n (vlevel_eval ls u)
  | VConst _ _ => fun _ => False
  | VApp f a => app (eval s f) (eval s a)
  | VLam A b => lam (eval s A) (fun x => eval (push s x) b)
  | VForallE A B => pi (eval s A) (fun x => eval (push s x) B)
  end.

Lemma eval_mono s t e : grows s t -> sub (eval s e) (eval t e).
Proof.
  revert s t. induction e; intros s t H; cbn [eval].
  - apply H.
  - intros u X; exact X.
  - intros u X; exact X.
  - apply app_mono; [apply IHe1|apply IHe2]; exact H.
  - apply lam_mono; [apply IHe1; exact H|].
    intros x y K. apply IHe2, push_grows; assumption.
  - apply pi_mono; [apply IHe1; exact H|].
    intros x y K. apply IHe2, push_grows; assumption.
Qed.

Lemma eval_eq (s t : Assignment) e :
  (forall i, eqv (s i) (t i)) -> eqv (eval s e) (eval t e).
Proof.
  intros E u. split; apply eval_mono; intros i v; apply E.
Qed.

Lemma eval_body s e : monotone (fun x => eval (push s x) e).
Proof.
  intros x y H. apply eval_mono, push_grows; [intros i u T; exact T|exact H].
Qed.

(** The chain index is shared between every coordinate in an assignment,
    including any new variable introduced by a binder. *)
Definition rises J (p : list token -> Assignment) :=
  forall k, chain J (fun i => p i k).
Definition joins J (p : list token -> Assignment) (s : Assignment) :=
  forall k, eqv (s k) (sup J (fun i => p i k)).

Lemma eval_chain J p e :
  rises J p -> chain J (fun i => eval (p i) e).
Proof.
  intros H i j L R T. apply eval_mono. intro k. exact (H k _ _ L R T).
Qed.

Lemma eval_sup J p s e : rises J p -> joins J p s ->
  eqv (eval s e) (sup J (fun i => eval (p i) e)).
Proof.
  revert p s. induction e; intros p s H T; cbn [eval].
  - apply T.
  - intro t. split.
    + intro a. destruct (start J) as [i h]. exists i. auto.
    + intros [i [_ a]]. exact a.
  - intro t. split; [contradiction|intros [i [_ a]]; exact a].
  - eapply eqv_trans; [apply app_congr; [exact (IHe1 p s H T)|exact (IHe2 p s H T)]|].
    apply app_sup; apply eval_chain; exact H.
  - eapply eqv_trans.
    + eapply (binder_eq (op := lam) (c := fun x => eval (push s x) e2));
        [exact (@lam_mono)|exact (IHe1 p s H T)|apply eval_body|apply eval_body|].
      intros x u; reflexivity.
    + apply lam_sup; [apply eval_chain; exact H|apply eval_body| |].
      * intros i j L R S x y K. apply eval_mono, push_grows; [|exact K].
        intro k. exact (H k _ _ L R S).
      * intros q Q. apply IHe2.
        -- intros [|k]; [exact Q|apply H].
        -- intros [|k]; [intro u; reflexivity|apply T].
  - eapply eqv_trans.
    + eapply (binder_eq (op := pi) (c := fun x => eval (push s x) e2));
        [exact (@pi_mono)|exact (IHe1 p s H T)|apply eval_body|apply eval_body|].
      intros x u; reflexivity.
    + apply pi_sup; [apply eval_chain; exact H|apply eval_body| |].
      * intros i j L R S x y K. apply eval_mono, push_grows; [|exact K].
        intro k. exact (H k _ _ L R S).
      * intros q Q. apply IHe2.
        -- intros [|k]; [exact Q|apply H].
        -- intros [|k]; [intro u; reflexivity|apply T].
Qed.

Lemma eval_cont s e : continuous (fun x => eval (push s x) e).
Proof.
  split; [apply eval_body|].
  intros J q Q. apply eval_sup.
  - intros [|k]; [exact Q|].
    intros i j L R S u a. exact a.
  - intros [|k]; [intro u; reflexivity|].
    intro u. split.
    + intro a. destruct (start J) as [i h]. exists i. auto.
    + intros [i [_ a]]. exact a.
Qed.

Lemma shift_push s t x m k :
  (forall i, eqv (s (vliftVar m i k)) (t i)) ->
  forall i, eqv (push s x (vliftVar m i (S k))) (push t x i).
Proof.
  intros H [|i]; [apply eqv_refl|].
  replace (vliftVar m (S i) (S k)) with (S (vliftVar m i k)); [apply H|].
  unfold vliftVar. change
    (S (if i <? k then i else m + i) = (if i <? k then S i else m + S i)).
  destruct (i <? k); lia.
Qed.

Lemma eval_shift s t e m k :
  (forall i, eqv (s (vliftVar m i k)) (t i)) ->
  eqv (eval s (vliftN m k e)) (eval t e).
Proof.
  revert s t k. induction e; intros s t k H; cbn [vliftN eval].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply eval_cont].
    intros x _. apply IHe2, shift_push. exact H.
  - apply pi_congr; [apply IHe1; exact H| |apply eval_cont].
    intros x _. apply IHe2, shift_push. exact H.
Qed.

Lemma eval_lift s e : eqv (eval s (vlift e)) (eval (tail s) e).
Proof.
  apply eval_shift. intro i. unfold vliftVar.
  replace (i <? 0) with false by (symmetry; apply Nat.ltb_ge; lia). apply eqv_refl.
Qed.

Lemma eval_subst s t u e :
  (forall i, eqv (eval s (u i)) (t i)) ->
  eqv (eval s (vsubst u e)) (eval t e).
Proof.
  revert s t u. induction e; intros s t u H; cbn [vsubst eval].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply eval_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply eval_lift|apply H].
  - apply pi_congr; [apply IHe1; exact H| |apply eval_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply eval_lift|apply H].
Qed.

Lemma eval_inst s e x :
  eqv (eval s (vinst0 e x)) (eval (push s (eval s x)) e).
Proof. rewrite vinst_eq_vsubst. apply eval_subst. intros [|i]; apply eqv_refl. Qed.

End Evaluation.

(** Term variables outside the scope of an expression have no effect.
    This permits testing closed equations with any one assignment. *)
Lemma eval_local n ls (s t : Assignment) e k : vclosedN k e ->
  (forall i, i < k -> eqv (s i) (t i)) -> eqv (eval n ls s e) (eval n ls t e).
Proof.
  revert s t k. induction e; intros s t k W H; cbn [eval].
  - apply H; exact W.
  - apply eqv_refl.
  - apply eqv_refl.
  - destruct W as [L R]. apply app_congr.
    + exact (IHe1 s t k L H).
    + exact (IHe2 s t k R H).
  - destruct W as [L R]. apply lam_congr; [exact (IHe1 s t k L H)| |apply eval_cont].
    intros x _. apply (IHe2 _ _ (S k) R). intros [|i] h; [apply eqv_refl|apply H; lia].
  - destruct W as [L R]. apply pi_congr; [exact (IHe1 s t k L H)| |apply eval_cont].
    intros x _. apply (IHe2 _ _ (S k) R). intros [|i] h; [apply eqv_refl|apply H; lia].
Qed.

Lemma eval_closed n ls s t e : vclosed e -> eqv (eval n ls s e) (eval n ls t e).
Proof. intro W. apply (@eval_local n ls s t e 0 W). intros i h. lia. Qed.

(** Instantiating a declaration at a list of levels amounts to changing
    its numerical level assignment, even under nested binders. *)
Lemma eval_levels n ls ks s e :
  eqv (eval n ls s (vinstL ks e)) (eval n (map (vlevel_eval ls) ks) s e).
Proof.
  revert s. induction e; intro s; cbn [eval vinstL].
  - apply eqv_refl.
  - rewrite vlevel_inst_eval. apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2].
  - apply lam_congr; [apply IHe1|intros; apply IHe2|apply eval_cont].
  - apply pi_congr; [apply IHe1|intros; apply IHe2|apply eval_cont].
Qed.

Print Assumptions push_grows.
Print Assumptions binder_eq.
Print Assumptions eval_mono.
Print Assumptions eval_eq.
Print Assumptions eval_body.
Print Assumptions eval_chain.
Print Assumptions eval_sup.
Print Assumptions eval_cont.
Print Assumptions shift_push.
Print Assumptions eval_shift.
Print Assumptions eval_lift.
Print Assumptions eval_subst.
Print Assumptions eval_inst.
Print Assumptions eval_local.
Print Assumptions eval_closed.
Print Assumptions eval_levels.
