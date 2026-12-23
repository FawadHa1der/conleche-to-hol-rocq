(** A decidable description of the image at each de Bruijn depth.
    Reduction preserves membership even without a subject-reduction
    theorem for the ambient environment. *)
From Stdlib Require Import Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas PatternConfluence.
From Joint Require Import Arrows StratChain Reduction WeakHead.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem render_scoped t : forall n, scoped n t <-> vclosedN n (render t).
Proof.
  induction t; intro n; cbn [render vclosedN scoped].
  - reflexivity.
  - rewrite IHt. assert (vclosedN n strat_bottom) by (split; [exact I|apply Nat.lt_0_succ]).
    tauto.
  - now rewrite IHt1, IHt2.
Qed.

(** Compare supports one index at a time. The fixed binder annotation
    contributes no free indices of its own. *)
Fixpoint uses (i : nat) (t : tm unit) : Prop :=
  match t with
  | var j => i = j
  | lam _ b => uses (S i) b
  | app f x => uses i f \/ uses i x
  end.

Fixpoint vuses (i : nat) (e : VExpr) : Prop :=
  match e with
  | VBVar j => i = j
  | VApp f x => vuses i f \/ vuses i x
  | VLam a b | VForallE a b => vuses i a \/ vuses (S i) b
  | _ => False
  end.

Theorem render_support t : forall i, uses i t <-> vuses i (render t).
Proof.
  induction t; intro j; cbn [uses vuses render strat_bottom].
  - reflexivity.
  - rewrite IHt. intuition discriminate.
  - now rewrite IHt1, IHt2.
Qed.

Definition bottom_tag A :=
  match A with
  | VForallE (VSort VLZero) (VBVar 0) => true
  | _ => false
  end.

Lemma bottom_tag_sound A : bottom_tag A = true -> A = strat_bottom.
Proof.
  destruct A as [| | | | | D B]; try discriminate.
  destruct D as [|[]| | | | ]; try discriminate.
  destruct B as [[|]| | | | | ]; discriminate || reflexivity.
Qed.

Fixpoint read_program (n : nat) (e : VExpr) : option (tm unit) :=
  match e with
  | VBVar i => if Nat.ltb i n then Some (var i) else None
  | VLam A b =>
    if bottom_tag A then option_map (lam tt) (read_program (S n) b) else None
  | VApp f x =>
    match read_program n f, read_program n x with
    | Some g, Some a => Some (app g a)
    | _, _ => None
    end
  | _ => None
  end.

Lemma read_render t : forall n, scoped n t -> read_program n (render t) = Some t.
Proof.
  induction t as [i|[] b ih|f p x q]; intros n h; cbn [render read_program bottom_tag strat_bottom].
  - now rewrite (proj2 (Nat.ltb_lt i n) h).
  - now rewrite (ih _ h).
  - now rewrite (p _ (proj1 h)), (q _ (proj2 h)).
Qed.

Theorem read_program_exact e : forall n t,
  read_program n e = Some t <-> scoped n t /\ render t = e.
Proof.
  induction e as [i|l|name levels|f p x q|A _ b r| ]; intros n t;
    split; try (intros [h <-]; now apply read_render);
    cbn [read_program]; try discriminate.
  - destruct (Nat.ltb i n) eqn:lt; [|discriminate]. injection 1 as <-.
    split; [now apply Nat.ltb_lt|reflexivity].
  - destruct (read_program n f) as [g|] eqn:h, (read_program n x) as [a|] eqn:k;
      try discriminate.
    injection 1 as <-. destruct (proj1 (p _ _) h) as [hg <-], (proj1 (q _ _) k) as [ha <-].
    split; [now split|reflexivity].
  - destruct (bottom_tag A) eqn:h, (read_program (S n) b) as [u|] eqn:k; try discriminate.
    injection 1 as <-. apply bottom_tag_sound in h. subst A.
    destruct (proj1 (r _ _) k) as [hu <-]. now split.
Qed.

Theorem scoped_step t u : @Arrows.step unit t u -> forall n, scoped n t -> scoped n u.
Proof.
  induction 1 as [a b x|a b c _ ih|f g x _ ih|f x y _ ih];
    intros n h; cbn [scoped] in *.
  - destruct h as [hb hx]. apply render_scoped. rewrite render_beta.
    apply vinst0_preserves_vclosedN; now apply render_scoped.
  - now apply ih.
  - split; [apply ih|]; tauto.
  - split; [|apply ih]; tauto.
Qed.

Theorem parallel_scoped E U pat G t q n :
  scoped n t -> VParRedTS E U pat G (render t) q ->
  exists u, scoped n u /\ render u = q.
Proof.
  intros sc path. apply all_parallel_image in path. destruct path as [u [path <-]].
  exists u. split; [|reflexivity]. induction path as [|x y _ ih h]; [exact sc|].
  exact (scoped_step h ih).
Qed.

Corollary wh_scoped E U pat G t q n :
  scoped n t -> VWHRedS E U pat G (render t) q ->
  exists u, scoped n u /\ render u = q.
Proof. intros sc path. exact (parallel_scoped sc (VWHRedS_parRedS path)). Qed.

Print Assumptions render_scoped.
Print Assumptions render_support.
Print Assumptions bottom_tag_sound.
Print Assumptions read_render.
Print Assumptions read_program_exact.
Print Assumptions scoped_step.
Print Assumptions parallel_scoped.
Print Assumptions wh_scoped.
