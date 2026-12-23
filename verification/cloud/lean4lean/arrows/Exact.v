Require Import List Arrows.

(** How much information does one typing carry? The first test never
    cancels an arrow. Comparing two types of an arbitrary term will need
    cancellation, which we verify for the generated relation [eqT]. *)

Record Congruence (R:tree -> tree -> Prop) : Prop := {
  cr : forall A, R A A;
  cs : forall A B, R A B -> R B A;
  ct : forall A B C, R A B -> R B C -> R A C;
  ca : forall A B C D, R A C -> R B D -> R (arr A B) (arr C D)
}.

Definition Cancels (R:tree -> tree -> Prop) :=
  forall A B C D, R (arr A B) (arr C D) -> R A C /\ R B D.

Definition FixedDomain (R:tree -> tree -> Prop) :=
  forall A B C, R (arr A B) (arr A C) -> R B C.

Definition Coherent (R:tree -> tree -> Prop) :=
  forall G t A B, typed R G t A -> typed R G t B -> R A B.

Definition compile := label (fun _:unit => leaf 0).
Definition Id : tm unit := lam tt (var 0).
Definition Universal (R:tree -> tree -> Prop) :=
  forall t, scoped 0 t -> forall T, mono T -> typed R nil (compile t) T.

Section Arbitrary.
Variable R : tree -> tree -> Prop.
Hypothesis H : Congruence R.

(** Push all changes of type to the end. *)
Lemma generation G t T (D:typed R G t T) :
  match t with
  | var i => exists U, nth_error G i = Some U /\ R U T
  | lam A b => exists B, typed R (A::G) b B /\ R (arr A B) T
  | app f x => exists A B, typed R G f (arr A B) /\ typed R G x A /\ R B T
  end.
Proof.
  pose proof (ct R H) as tr. induction D; simpl.
  - exists T. split; auto. exact (cr R H T).
  - exists B. split; auto. exact (cr R H _).
  - exists A, B. repeat split; auto. exact (cr R H B).
  - destruct t; simpl in *.
    + destruct IHD as [U [E F]]. exists U. split; eauto.
    + destruct IHD as [U [E F]]. exists U. split; eauto.
    + destruct IHD as [U [V [E [F J]]]]. exists U, V. repeat split; eauto.
Qed.

Theorem identity_test :
  typed R nil (compile Id) (leaf 0) <-> R (leaf 0) (arr (leaf 0) (leaf 0)).
Proof.
  split.
  - intro D. destruct (generation _ _ _ D) as [B [Db E]].
    destruct (generation _ _ _ Db) as [U [L F]].
    simpl in L. inversion L. subst U.
    apply (cs R H). eapply (ct R H); [apply (ca R H); [apply (cr R H)|exact F]|exact E].
  - intro E. eapply changeT; [|exact (cs R H _ _ E)].
    apply introT. apply lookup. reflexivity.
Qed.

Lemma least_conversion (recursive:R (leaf 0) (arr (leaf 0) (leaf 0))) :
  forall A B, eqT A B -> R A B.
Proof.
  destruct H. induction 1; eauto.
Qed.

Theorem identity_universal :
  typed R nil (compile Id) (leaf 0) <-> Universal R.
Proof.
  split.
  - intro D. apply identity_test in D. intros t S T M.
    assert (transport:forall G x A, typed eqT G x A -> typed R G x A).
    { induction 1; eauto using lookup, introT, elimT, changeT, least_conversion. }
    apply transport. apply recursive_type; auto.
  - intro U. apply U; [simpl; auto|constructor].
Qed.

Theorem exact_coherence : Coherent R <-> FixedDomain R.
Proof.
  split.
  - intros coh A B C E.
    pose (G := A :: arr A B :: nil).
    assert (f : typed R G (var 1) (arr A B)) by (apply lookup; reflexivity).
    assert (x : typed R G (var 0) A) by (apply lookup; reflexivity).
    apply (coh G (app (var 1) (var 0))).
    + eapply elimT; eassumption.
    + eapply elimT; [|exact x]. eapply changeT; eassumption.
  - intros inj G t A B' D. revert B'.
    induction D; intros T' D'.
    + destruct (generation _ _ _ D') as [U [L F]]. congruence.
    + destruct (generation _ _ _ D') as [U [L F]].
      eapply (ct R H); [apply (ca R H); [apply (cr R H)|apply IHD; exact L]|exact F].
    + destruct (generation _ _ _ D') as [U [V [L [X F]]]].
      eapply (ct R H); [|exact F]. apply (inj A).
      eapply (ct R H); [exact (IHD1 _ L)|].
      apply (ca R H); [apply (cs R H); exact (IHD2 _ X)|apply (cr R H)].
    + eapply (ct R H); [apply (cs R H); eassumption|apply IHD; exact D'].
Qed.

(** The two derivations can even share an open term in a nonempty context. *)
Theorem witness_test (inj:FixedDomain R) :
  (exists G t, typed R G t (leaf 0) /\ typed R G t (arr (leaf 0) (leaf 0)))
  <-> Universal R.
Proof.
  split.
  - intros [G [t [D E]]]. apply identity_universal. apply identity_test.
    exact (proj2 exact_coherence inj _ _ _ _ D E).
  - intro U. exists nil, (compile Id). split; apply U; simpl; auto; repeat constructor.
Qed.
End Arbitrary.

(** Canonical representatives for the least congruence. A nonzero leaf
    anywhere survives. Folding only loses the pair (zero, zero), so it
    is invertible on pairs even though its answer can be a leaf. *)
Definition pack (A B:tree) : tree :=
  match A,B with leaf 0, leaf 0 => leaf 0 | _,_ => arr A B end.

Fixpoint nf (T:tree) : tree :=
  match T with
  | leaf n => leaf n
  | arr A B => pack (nf A) (nf B)
  end.

Definition unpack (T:tree) : tree * tree :=
  match T with arr A B => (A,B) | _ => (leaf 0, leaf 0) end.

Lemma unpack_pack A B : unpack (pack A B) = (A,B).
Proof. destruct A as [[|n]|], B as [[|m]|]; reflexivity. Qed.

Lemma pack_sound A B : eqT (pack A B) (arr A B).
Proof. destruct A as [[|n]|], B as [[|m]|]; first [apply unfoldT|apply reflT]. Qed.

Lemma nf_sound T : eqT (nf T) T.
Proof.
  induction T; simpl; [constructor|].
  eapply transT; [apply pack_sound|apply congrT; assumption].
Qed.

Theorem normal_forms A B : eqT A B <-> nf A = nf B.
Proof.
  split.
  - induction 1; simpl; congruence.
  - intro E. eapply transT; [apply symT; apply nf_sound|]. rewrite E. apply nf_sound.
Qed.

Theorem recursive_cancels : Cancels eqT.
Proof.
  intros A B C D E. apply normal_forms in E. simpl in E.
  apply (f_equal unpack) in E. rewrite !unpack_pack in E.
  split; apply normal_forms; congruence.
Qed.

Lemma recursive_congruence : Congruence eqT.
Proof. constructor; eauto using reflT, symT, transT, congrT. Qed.

Theorem recursive_coherent : Coherent eqT.
Proof.
  apply (exact_coherence _ recursive_congruence).
  intros A B C E. exact (proj2 (recursive_cancels _ _ _ _ E)).
Qed.

Lemma mono_conversion A B : eqT A B -> (mono A <-> mono B).
Proof.
  induction 1.
  - reflexivity.
  - symmetry. assumption.
  - now rewrite IHeqT1, IHeqT2.
  - split; intro M; inversion M; subst; apply join; (apply IHeqT1 || apply IHeqT2); auto.
  - split; intros; repeat constructor.
Qed.

Lemma scoped_typing R G t T (D:typed R G t T) : scoped (length G) t.
Proof.
  induction D; simpl in *; auto.
  apply nth_error_Some. congruence.
Qed.

(** Whether the result type mentions any other leaf is the sole constraint
    beyond scoping. Intermediate typing derivations may use arbitrary types. *)
Theorem exact_spectrum t T :
  typed eqT nil (compile t) T <-> scoped 0 t /\ mono T.
Proof.
  split.
  - intro D. pose proof (scoped_typing _ _ _ _ D) as S.
    unfold compile in S. apply scoped_label in S. split; [exact S|].
    assert (D0: typed eqT nil (compile t) (leaf 0)).
    { apply recursive_type; auto. constructor. }
    apply (mono_conversion _ _ (recursive_coherent _ _ _ _ D0 D)). constructor.
  - intros [S M]. apply recursive_type; auto.
Qed.

(** Every arrow has the same tag, distinct from every leaf. *)
Definition tag T := match T with leaf n => Some n | arr _ _ => None end.
Definition tags A B := tag A = tag B.

Lemma tags_congruence : Congruence tags.
Proof. constructor; unfold tags; simpl; intros; congruence. Qed.

Theorem failure_of_preservation :
  let redex := compile (app Id Id) in
  let value := compile Id in
  (forall T, typed tags nil redex T) /\ step redex value /\
  ~typed tags nil value (leaf 0) /\ ~Universal tags.
Proof.
  intros redex value.
  assert (I : typed tags nil value (arr (leaf 0) (leaf 0))).
  { apply introT. apply lookup. reflexivity. }
  assert (bad : ~typed tags nil value (leaf 0)).
  { unfold value. rewrite (identity_test tags tags_congruence). discriminate. }
  split.
  - intro T. eapply elimT; [|exact I]. eapply changeT; [exact I|reflexivity].
  - split; [apply beta|]. split; [exact bad|].
    rewrite <- (identity_universal tags tags_congruence). exact bad.
Qed.

(** A second boundary lies strictly above coherence. Apply the open
    constant function (lambda x:A. y) to z in the context z:C, y:B.
    Preservation at just these redexes detects codomain cancellation
    even when the two domains differ. *)
Definition Codomain (R:tree -> tree -> Prop) :=
  forall A B C D, R (arr A B) (arr C D) -> R B D.

Definition probe A : tm tree := app (lam A (var 2)) (var 0).
Lemma probe_step A : step (probe A) (var 1).
Proof. exact (@beta tree A (var 2) (var 0)). Qed.

Definition ProbeSafe (R:tree -> tree -> Prop) :=
  forall A B C D, typed R (C::B::nil) (probe A) D ->
                  typed R (C::B::nil) (var 1) D.

Theorem probe_test R (H:Congruence R) : ProbeSafe R <-> Codomain R.
Proof.
  split.
  - intros safe A B C D E.
    assert (red: typed R (C::B::nil) (probe A) D).
    { eapply elimT with (A:=C).
      - eapply changeT; [|exact E]. apply introT. apply lookup. reflexivity.
      - apply lookup. reflexivity. }
    destruct (generation _ H _ _ _ (safe _ _ _ _ red)) as [U [L F]].
    simpl in L. congruence.
  - intros cancel A B C D red.
    destruct (generation _ H _ _ _ red) as [U [V [L [_ F]]]].
    destruct (generation _ H _ _ _ L) as [W [K J]].
    destruct (generation _ H _ _ _ K) as [Z [E N]].
    simpl in E. inversion E. subst Z.
    eapply changeT with (A:=B); [apply lookup; reflexivity|].
    eapply (ct R H); [exact N|].
    eapply (ct R H); [apply (cancel _ _ _ _ J)|exact F].
Qed.

Theorem safe_coherent R (H:Congruence R) : ProbeSafe R -> Coherent R.
Proof.
  rewrite (probe_test R H), (exact_coherence R H).
  intros cancel A B C E. exact (cancel _ _ _ _ E).
Qed.

(** Weight is injective in the right argument for a fixed left input.
    Swapping the inputs can nevertheless change the right argument. *)
Fixpoint weight T :=
  match T with leaf n => n | arr A B => weight A + weight B end.
Definition weighs A B := weight A = weight B.

Theorem coherent_unsafe :
  Congruence weighs /\ Coherent weighs /\ ~ProbeSafe weighs.
Proof.
  assert (H : Congruence weighs).
  { constructor; unfold weighs; simpl; intros; congruence. }
  split; [exact H|]. split.
  - apply (exact_coherence weighs H). intros A B C E.
    unfold weighs in *. simpl in E. exact (proj1 (PeanoNat.Nat.add_cancel_l _ _ _) E).
  - rewrite (probe_test weighs H). intro F.
    specialize (F (leaf 0) (leaf 1) (leaf 1) (leaf 0) eq_refl). discriminate.
Qed.

Print Assumptions identity_test.
Print Assumptions identity_universal.
Print Assumptions exact_coherence.
Print Assumptions witness_test.
Print Assumptions normal_forms.
Print Assumptions recursive_cancels.
Print Assumptions recursive_coherent.
Print Assumptions exact_spectrum.
Print Assumptions failure_of_preservation.
Print Assumptions probe_step.
Print Assumptions probe_test.
Print Assumptions safe_coherent.
Print Assumptions coherent_unsafe.
