(** Generalize SparseEval's interpretation to arbitrary sort values.
    Use the same graph and assignment operations. Bundle monotonicity
    with the directed-union law so both binders share one proof. *)
From Joint Require Export SparseEval Marked.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record regular (F : Assignment -> Val) : Prop := {
  increasing : forall s t, grows s t -> sub (F s) (F t);
  directed : forall J p s, rises J p -> joins J p s ->
    eqv (F s) (sup J (fun i => F (p i)))
}.

Lemma regular_chain F J p :
  regular F -> rises J p -> chain J (fun i => F (p i)).
Proof.
  intros R H i j L K S. apply (increasing R). intro k. exact (H k _ _ L K S).
Qed.

Lemma regular_body F s :
  regular F -> monotone (fun x => F (push s x)).
Proof.
  intros R x y X. apply (increasing R), push_grows; [intro; apply sub_refl|exact X].
Qed.

Lemma regular_cont F s : regular F -> continuous (fun x => F (push s x)).
Proof.
  intro R. split; [exact (@regular_body _ s R)|].
  intros J p H. apply (directed R).
  - intros [|k]; [exact H|]. intros i j L K S. apply sub_refl.
  - intros [|k]; [apply eqv_refl|]. intro u. split.
    + intro a. destruct (start J) as [i h]. exists i. auto.
    + intros [i [_ a]]. exact a.
Qed.

Definition binder_sup (op : Val -> (Val -> Val) -> Val) :=
  forall J A b bs, chain J A -> monotone b ->
    (forall i j, active J i -> active J j -> step J i j ->
      forall x y, sub x y -> sub (bs i x) (bs j y)) ->
    (forall q, chain J q -> eqv (b (sup J q)) (sup J (fun i => bs i (q i)))) ->
    eqv (op (sup J A) b) (sup J (fun i => op (A i) (bs i))).

Lemma regular_bind op A B : binder_mono op -> binder_sup op ->
  regular A -> regular B ->
  regular (fun s => op (A s) (fun x => B (push s x))).
Proof.
  intros M W L R. split.
  - intros s t H. apply M; [exact (increasing L H)|].
    intros x y xy. exact (increasing R (push_grows H xy)).
  - intros J p s H T. eapply eqv_trans.
    + eapply (binder_eq (op := op) (c := fun x => B (push s x)));
        [exact M|exact (directed L H T)|apply regular_body|apply regular_body|intro; apply eqv_refl];
        exact R.
    + apply W; [exact (regular_chain L H)|exact (@regular_body _ s R)| |].
      * intros i j a b h x y xy. apply (increasing R), push_grows; [|assumption].
        intro k. exact (H k _ _ a b h).
      * intros q Q. apply (directed R).
        -- intros [|k]; [exact Q|apply H].
        -- intros [|k]; [apply eqv_refl|apply T].
Qed.

Lemma regular_fixed x : regular (fun _ => x).
Proof.
  split; [intros; apply sub_refl|].
  intros J p s H T t. split.
  - intro a. destruct (start J) as [i h]. exists i. auto.
  - intros [i [_ a]]. exact a.
Qed.

Section Generic.
Variable sorts : VLevel -> Val.

Fixpoint denote (s : Assignment) (e : VExpr) : Val :=
  match e with
  | VBVar i => s i
  | VSort u => sorts u
  | VConst _ _ => fun _ => False
  | VApp f a => app (denote s f) (denote s a)
  | VLam A b => lam (denote s A) (fun x => denote (push s x) b)
  | VForallE A B => pi (denote s A) (fun x => denote (push s x) B)
  end.

Lemma denote_regular e : regular (fun s => denote s e).
Proof.
  induction e; cbn [denote].
  - split; [intros s t H; apply H|intros J p s H T; apply T].
  - apply regular_fixed.
  - apply regular_fixed.
  - split.
    + intros s t H. exact (app_mono (increasing IHe1 H) (increasing IHe2 H)).
    + intros J p s H T. eapply eqv_trans.
      * exact (app_congr (directed IHe1 H T) (directed IHe2 H T)).
      * exact (app_sup (regular_chain IHe1 H) (regular_chain IHe2 H)).
  - exact (regular_bind (@lam_mono) (@lam_sup) IHe1 IHe2).
  - exact (regular_bind (@pi_mono) (@pi_sup) IHe1 IHe2).
Qed.

Lemma denote_cont s e : continuous (fun x => denote (push s x) e).
Proof. exact (@regular_cont _ s (denote_regular e)). Qed.

(** The raw syntax arguments follow SparseEval.eval_shift and
    SparseEval.eval_subst. The sort cases now work for any assignment. *)
Lemma denote_shift s t e m k :
  (forall i, eqv (s (vliftVar m i k)) (t i)) ->
  eqv (denote s (vliftN m k e)) (denote t e).
Proof.
  revert s t k. induction e; intros s t k H; cbn [vliftN denote].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2, shift_push. exact H.
  - apply pi_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2, shift_push. exact H.
Qed.

Lemma denote_lift s e : eqv (denote s (vlift e)) (denote (SparseEval.tail s) e).
Proof.
  apply denote_shift. intro i. unfold vliftVar.
  replace (i <? 0) with false by (symmetry; apply Nat.ltb_ge; lia). apply eqv_refl.
Qed.

Lemma denote_subst s t u e :
  (forall i, eqv (denote s (u i)) (t i)) ->
  eqv (denote s (vsubst u e)) (denote t e).
Proof.
  revert s t u. induction e; intros s t u H; cbn [vsubst denote].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply denote_lift|apply H].
  - apply pi_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply denote_lift|apply H].
Qed.

Lemma denote_inst s e x :
  eqv (denote s (vinst0 e x)) (denote (push s (denote s x)) e).
Proof. rewrite vinst_eq_vsubst. apply denote_subst. intros [|i]; apply eqv_refl. Qed.

End Generic.

(** Compatibility with the original single-valuation interpretation. *)
Lemma old_denotation n ls :
  denote (fun u => U n (vlevel_eval ls u)) = SparseEval.eval n ls.
Proof. reflexivity. Qed.

Definition marked_sorts n m ls js u := M n m (vlevel_eval ls u) (vlevel_eval js u).
Definition eval n m ls js := denote (marked_sorts n m ls js).

Lemma eval_cont n m ls js s e :
  continuous (fun x => eval n m ls js (push s x) e).
Proof. apply denote_cont. Qed.

Lemma eval_lift n m ls js s e :
  eqv (eval n m ls js s (vlift e)) (eval n m ls js (SparseEval.tail s) e).
Proof. apply denote_lift. Qed.

Lemma eval_inst n m ls js s e x :
  eqv (eval n m ls js s (vinst0 e x))
    (eval n m ls js (push s (eval n m ls js s x)) e).
Proof. apply denote_inst. Qed.

Print Assumptions regular_chain.
Print Assumptions regular_body.
Print Assumptions regular_cont.
Print Assumptions regular_bind.
Print Assumptions regular_fixed.
Print Assumptions denote_regular.
Print Assumptions denote_cont.
Print Assumptions denote_shift.
Print Assumptions denote_lift.
Print Assumptions denote_subst.
Print Assumptions denote_inst.
Print Assumptions old_denotation.
Print Assumptions eval_cont.
Print Assumptions eval_lift.
Print Assumptions eval_inst.
