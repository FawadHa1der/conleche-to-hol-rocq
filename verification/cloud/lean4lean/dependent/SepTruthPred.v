(** A constructive intersection-type normalization argument for the
    computational part of a proof. Predicates are indexed by terms
    and may quantify over *all* predicates satisfying saturation.
    No evaluation of a lambda's annotation is required. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory PatternConfluence.
From Joint Require Import NestNeutral NestRun SepTruthHead StratChain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Halts (e : VExpr) := exists n y, headRun n e = Some y.

Record Admissible (P : VExpr -> Prop) : Prop := {
  ad_neutral : forall n, Neutral n -> P n;
  ad_step : forall f g, headStep f = Some g -> P g -> P f;
  ad_halts : forall e, P e -> Halts e
}.

Record Shape := {
  accepts : VExpr -> Prop;
  admissible : Admissible accepts
}.
Coercion accepts : Shape >-> Funclass.

Lemma shape_neutral {P : Shape} {n} : Neutral n -> P n.
Proof. exact (@ad_neutral _ (admissible P) n). Qed.
Lemma shape_step {P : Shape} {f g} : headStep f = Some g -> P g -> P f.
Proof. exact (@ad_step _ (admissible P) f g). Qed.
Lemma shape_halts {P : Shape} {e} : P e -> Halts e.
Proof. exact (@ad_halts _ (admissible P) e). Qed.

Lemma halt_neutral {n} : Neutral n -> Halts n.
Proof.
  intros H. exists 1,n. cbn [headRun]. assert (E : headStep n = None).
  { induction H; [reflexivity|]. cbn [headStep]. rewrite IHNeutral.
    destruct H; reflexivity. }
  now rewrite E.
Qed.

Lemma halt_step {f g} : headStep f = Some g -> Halts g -> Halts f.
Proof. intros E [n [y D]]. exists (S n),y. cbn [headRun]. now rewrite E. Qed.

Definition weak_shape : Shape.
Proof.
  refine {| accepts := Halts |}.
  constructor; [intros; now apply halt_neutral|intros; eapply halt_step; eauto|auto].
Defined.

Lemma app_halts f x : Halts (VApp f x) -> Halts f.
Proof.
  intros [n [y H]]. revert f x y H.
  induction n as [|n ih]; intros f x y H; [discriminate|].
  cbn [headRun headStep] in H. destruct (headStep f) as [g|] eqn:r.
  - exact (halt_step r (ih _ _ _ H)).
  - exists 1,f. cbn [headRun]. now rewrite r.
Qed.

Definition arrows_shape (A B : Shape) : Shape.
Proof.
  refine {| accepts := fun e => forall x, A x -> B (VApp e x) |}.
  constructor.
  - intros n H x X. apply shape_neutral. constructor. exact H.
  - intros f g E D x X. eapply shape_step; [|exact (D _ X)].
    cbn [headStep]. now rewrite E.
  - intros f F. exact (app_halts (shape_halts (F _ (shape_neutral (neu_var 0))))).
Defined.

(** Arbitrary intersections need not be over a predicatively smaller
    collection. [Shape] itself is an admissible index type. *)
Definition all_shape (I : Type) (F : I -> Shape) : Shape.
Proof.
  refine {| accepts := fun e => Halts e /\ forall i, F i e |}.
  constructor.
  - intros n H. split; [exact (halt_neutral H)|]. intros; exact (shape_neutral H).
  - intros f g E [D K]. split; [exact (halt_step E D)|].
    intros i. exact (shape_step E (K i)).
  - intros f W; exact (proj1 W).
Defined.

Definition ShapeContext := list Shape.
Definition MatchesShapes (G : ShapeContext) (s : VSubst) :=
  forall i A, nth_error G i = Some A -> A (s i).
Definition FitsShape (G : ShapeContext) (x : VExpr) (A : Shape) :=
  forall s, MatchesShapes G s -> A (vsubst s x).

Lemma shape_var G i A : nth_error G i = Some A -> FitsShape G (VBVar i) A.
Proof. intros h s m. exact (m _ _ h). Qed.

Lemma shape_shift G s (A : Shape) x : MatchesShapes G s -> A x ->
  MatchesShapes (A :: G) (vsubst_cons s x).
Proof.
  intros m h [|i] B D; cbn in D.
  - inversion D; subst; exact h.
  - exact (m _ _ D).
Qed.

Lemma shape_lambda G D b A B :
  FitsShape (A :: G) b B -> FitsShape G (VLam D b) (arrows_shape A B).
Proof.
  intros H s m x h. eapply shape_step.
  - reflexivity.
  - rewrite vinst_vlift_cons. exact (H _ (shape_shift m h)).
Qed.

Lemma shape_app G f x A B :
  FitsShape G f (arrows_shape A B) -> FitsShape G x A ->
  FitsShape G (VApp f x) B.
Proof. intros H K s m; exact (H s m _ (K s m)). Qed.

Lemma shape_intro {I} G x (F : I -> Shape) (i0 : I) :
  (forall i, FitsShape G x (F i)) -> FitsShape G x (all_shape F).
Proof.
  intros H s m. split; [exact (shape_halts (H i0 s m))|].
  intros i. exact (H i s m).
Qed.

Lemma shape_elim {I} G x (F : I -> Shape) (i : I) :
  FitsShape G x (all_shape F) -> FitsShape G x (F i).
Proof. intros H s m. exact (proj2 (H s m) i). Qed.

Lemma shape_here G x A : FitsShape G x A -> A x.
Proof.
  intros H. assert (M : MatchesShapes G vsubst_id).
  { intros i B _. apply shape_neutral. constructor. }
  rewrite <- (vsubst_id_eq x). exact (H _ M).
Qed.

Theorem shape_consistency G e (A B : Shape) U :
  FitsShape G e (arrows_shape A B) ->
  ~ VHasType venv_empty U [] e strat_bottom.
Proof.
  intros H t. pose proof (shape_here H _ (shape_neutral (neu_var 0))) as r.
  destruct (shape_halts r) as [n [y K]].
  pose proof (truth_fresh t) as p.
  destruct (VIsDefEq_closedN (VEnvWF_closed VEnvWF_empty) t I) as [C _].
  unfold vlift in p. rewrite (@vclosedN_vliftN_eq e 1 0 C) in p.
  rewrite (truth_diverges p) in K. discriminate.
Qed.

Print Assumptions all_shape.
Print Assumptions shape_consistency.
