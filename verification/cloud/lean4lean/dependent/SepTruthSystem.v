(** A Church-style System F restriction on the computational syntax.
    The result excludes bottom proofs in this fragment unconditionally.
    Type abstraction is represented by an ordinary lambda, and type
    application by an ordinary application. The types passed in these
    applications are never inspected by a proof, so their raw VExpr
    syntax, as well as annotations on binders, is unrestricted.

    The judgment is deliberately separate from LeanPort's VHasType.
    A derivation of VHasType is never assumed to give such a typing. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas SubstTheory.
From Joint Require Import StratChain NestRun NestNeutral SepTruthHead SepTruthPred.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive FType :=
| ft_var (i : nat)
| ft_arr (a b : FType)
| ft_all (a : FType).

Definition FEnv := nat -> Shape.
Definition fpush (p : Shape) (r : FEnv) : FEnv :=
  fun i => match i with 0 => p | S j => r j end.

Definition raw_forall (F : Shape -> Shape) : Shape.
Proof.
  refine {| accepts := fun e => forall x p, F p (VApp e x) |}.
  constructor.
  - intros n H x p. apply shape_neutral. constructor. exact H.
  - intros f g E R x p. eapply shape_step; [|exact (R x p)].
    cbn [headStep]. rewrite E; reflexivity.
  - intros e P. exact (app_halts (shape_halts (P (VBVar 0) weak_shape))).
Defined.

(** [runF] is a genuine impredicative interpretation. The index
    for the intersection at [ft_all] is [Shape] itself. *)
Fixpoint runF (r : FEnv) (A : FType) : Shape :=
  match A with
  | ft_var i => r i
  | ft_arr A B => arrows_shape (runF r A) (runF r B)
  | ft_all B => raw_forall (fun p => runF (fpush p r) B)
  end.

Definition FSub := nat -> FType.
Definition grow (f : nat -> nat) : nat -> nat :=
  fun i => match i with 0 => 0 | S j => S (f j) end.

Fixpoint renameF (f : nat -> nat) (A : FType) : FType :=
  match A with
  | ft_var i => ft_var (f i)
  | ft_arr A B => ft_arr (renameF f A) (renameF f B)
  | ft_all B => ft_all (renameF (grow f) B)
  end.

Definition liftF (s : FSub) : FSub := fun i =>
  match i with 0 => ft_var 0 | S j => renameF S (s j) end.

Fixpoint substF (s : FSub) (A : FType) : FType :=
  match A with
  | ft_var i => s i
  | ft_arr A B => ft_arr (substF s A) (substF s B)
  | ft_all B => ft_all (substF (liftF s) B)
  end.

Definition plugF B A := substF (fun i =>
  match i with 0 => A | S j => ft_var j end) B.

Definition PEqual (p q : Shape) := forall e, p e <-> q e.

Lemma p_arr {p q p' q'} : PEqual p p' -> PEqual q q' ->
  PEqual (arrows_shape p q) (arrows_shape p' q').
Proof.
  intros H K e; split; intros D x X; apply K; apply D; apply H; exact X.
Qed.

Lemma p_all {F G : Shape -> Shape} :
  (forall p, PEqual (F p) (G p)) -> PEqual (raw_forall F) (raw_forall G).
Proof.
  intros H e; split; intros K x p; apply (H p); exact (K x p).
Qed.

Lemma runF_rename A : forall f s t,
  (forall i, PEqual (s (f i)) (t i)) ->
  PEqual (runF s (renameF f A)) (runF t A).
Proof.
  induction A; intros f s t K; cbn [runF renameF].
  - apply K.
  - apply p_arr; auto.
  - apply p_all. intros p. apply IHA.
    intros [|i]; [intros e; reflexivity|apply K].
Qed.

Lemma runF_subst A : forall f s t,
  (forall i, PEqual (runF s (f i)) (t i)) ->
  PEqual (runF s (substF f A)) (runF t A).
Proof.
  induction A; intros f s t K; cbn [runF substF].
  - apply K.
  - apply p_arr; auto.
  - apply p_all. intros p. apply IHA.
    intros [|i]; [intros e; reflexivity|].
    cbn [liftF]. intros e. transitivity (runF s (f i) e).
    + apply runF_rename. intros j x; reflexivity.
    + apply K.
Qed.

Lemma runF_plug r B A : PEqual (runF r (plugF B A)) (runF (fpush (runF r A) r) B).
Proof.
  apply runF_subst. intros [|i] e; reflexivity.
Qed.

(** A [None] slot is a formal type parameter. A variable occurrence
    in the proof spine can only refer to a [Some] computational slot. *)
Definition lift_ctx G := map (option_map (renameF S)) G.

Inductive FTyping : list (option FType) -> VExpr -> FType -> Prop :=
| ft_use G i A :
  nth_error G i = Some (Some A) -> FTyping G (VBVar i) A
| ft_lam G D b A B :
  FTyping (Some A :: G) b B -> FTyping G (VLam D b) (ft_arr A B)
| ft_app G f x A B :
  FTyping G f (ft_arr A B) -> FTyping G x A -> FTyping G (VApp f x) B
| ft_abs G D b B :
  FTyping (None :: lift_ctx G) b B -> FTyping G (VLam D b) (ft_all B)
| ft_spec G f x A B :
  FTyping G f (ft_all B) -> FTyping G (VApp f x) (plugF B A).

Print Assumptions runF_plug.

Definition FMatches G (r : FEnv) (s : VSubst) := forall i A,
  nth_error G i = Some (Some A) -> runF r A (s i).

Lemma fmatches_cons G r s A x :
  FMatches G r s -> runF r A x -> FMatches (Some A :: G) r (vsubst_cons s x).
Proof.
  intros H K [|i] B L; cbn [nth_error] in L.
  - inversion L; subst. exact K.
  - exact (H _ _ L).
Qed.

Lemma fmatches_abs G r s p x : FMatches G r s ->
  FMatches (None :: lift_ctx G) (fpush p r) (vsubst_cons s x).
Proof.
  intros H [|i] B L; cbn [nth_error] in L; [discriminate|].
  unfold lift_ctx in L. rewrite nth_error_map in L.
  destruct (nth_error G i) as [[C|]|] eqn:N; try discriminate.
  inversion L; subst. eapply runF_rename; [|exact (H _ _ N)].
  intros j z; reflexivity.
Qed.

Theorem system_F_sound G e A : FTyping G e A ->
  forall r s, FMatches G r s -> runF r A (vsubst s e).
Proof.
  intros H. induction H; intros r s K.
  - exact (K _ _ H).
  - intros x X. eapply shape_step; [reflexivity|]. rewrite vinst_vlift_cons.
    exact (IHFTyping _ _ (fmatches_cons K X)).
  - exact (IHFTyping1 _ _ K _ (IHFTyping2 _ _ K)).
  - intros x p. eapply shape_step; [reflexivity|]. rewrite vinst_vlift_cons.
    exact (IHFTyping _ _ (fmatches_abs p x K)).
  - apply runF_plug. exact (IHFTyping _ _ K (vsubst s x) (runF r A)).
Qed.

Lemma system_F_here G e A : FTyping G e A -> forall r, runF r A e.
Proof.
  intros H r. rewrite <- (vsubst_id_eq e).
  apply (system_F_sound H). intros i B _. apply shape_neutral; constructor.
Qed.

Lemma system_F_test A : forall e r, runF r A e -> Halts (VApp e truth_var)
  \/ (exists i, A = ft_var i).
Proof.
  destruct A as [i|A B|B]; intros e r R.
  - right; eauto.
  - left. exact (shape_halts (R _ (shape_neutral (neu_var 0)))).
  - left. exact (shape_halts (R truth_var weak_shape)).
Qed.

Theorem system_F_applied G e A : FTyping G e A -> Halts (VApp e truth_var).
Proof.
  intros H. pose (r := fun _ : nat => arrows_shape weak_shape weak_shape).
  pose proof (system_F_here H r) as R.
  destruct (@system_F_test A e r R) as [Y|[i ->]]; [exact Y|].
  exact (shape_halts (R _ (shape_neutral (neu_var 0)))).
Qed.

Theorem system_F_consistency {G e A} U :
  FTyping G e A -> ~ VHasType venv_empty U [] e strat_bottom.
Proof.
  intros H t. destruct (system_F_applied H) as [n [y K]].
  pose proof (truth_fresh t) as p.
  destruct (VIsDefEq_closedN (VEnvWF_closed VEnvWF_empty) t I) as [C _].
  unfold vlift in p. rewrite (@vclosedN_vliftN_eq e 1 0 C) in p.
  rewrite (truth_diverges p) in K. discriminate.
Qed.

Print Assumptions system_F_sound.
Print Assumptions system_F_consistency.
