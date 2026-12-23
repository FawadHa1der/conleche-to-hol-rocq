(** An infinite family of closed applications with no weak-head normal
    form. A leaf is a lambda whose body is a binary application tree of
    at least two copies of the bound variable. Parentheses, arities and
    leaves can vary independently. *)
From Stdlib Require Import Bool.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead.
Set Implicit Arguments.
Unset Strict Implicit.

Module Duplicators.

(** Inside a binder, all leaves are index zero. *)
Inductive Body : tm unit -> Prop :=
| atom : Body (var 0)
| pair a b : Body a -> Body b -> Body (app a b).

(** Outside binders, all leaves are duplicators. *)
Inductive Tree : tm unit -> Prop :=
| duplicator a b : Body a -> Body b -> Tree (lam tt (app a b))
| fork f x : Tree f -> Tree x -> Tree (app f x).

Fixpoint copies (b : tm unit) : bool :=
  match b with
  | var 0 => true
  | app l r => copies l && copies r
  | _ => false
  end.

Fixpoint treeb (t : tm unit) : bool :=
  match t with
  | lam _ (app a b) => copies a && copies b
  | app f x => treeb f && treeb x
  | _ => false
  end.

Lemma copies_exact b : copies b = true <-> Body b.
Proof.
  split.
  - induction b as [[|i]|[] b ih|a ha b hb]; cbn; try discriminate.
    + constructor.
    + rewrite andb_true_iff. intros [l r]. now constructor; auto.
  - induction 1; cbn; [reflexivity|]. now rewrite IHBody1, IHBody2.
Qed.

Lemma treeb_exact t : treeb t = true <-> Tree t.
Proof.
  split.
  - induction t as [i|[] [i|[] b|a b] ih|f hf x hx]; cbn; try discriminate.
    + rewrite andb_true_iff, !copies_exact. intros [l r]. now constructor.
    + rewrite andb_true_iff. intros [l r]. now constructor; auto.
  - induction 1; cbn.
    + apply andb_true_iff. split; now apply copies_exact.
    + now rewrite IHTree1, IHTree2.
Qed.

Lemma body_scoped b : Body b -> scoped 1 b.
Proof. induction 1; [exact (le_n 1)|now split]. Qed.

Lemma tree_closed t : Tree t -> scoped 0 t.
Proof. induction 1; [split; now apply body_scoped|now split]. Qed.

Lemma replace_body b x : Body b -> Tree x -> Tree (sub 0 x b).
Proof.
  intros h hx. induction h; [exact hx|].
  exact (fork IHh1 IHh2).
Qed.

Lemma body_inert b : Body b -> forall c, ~ Arrows.step b c.
Proof.
  induction 1 as [|a b ha ia hb ib]; intros c h; inversion h; subst.
  - inversion ha.
  - eapply ia; eassumption.
  - eapply ib; eassumption.
Qed.

Lemma wh_progress t : Tree t -> forall x, exists y, wh_step (app t x) y.
Proof.
  induction 1 as [a b ha hb|f x hf ih hx _]; intro z.
  - eexists. apply wh_beta.
  - destruct (ih x) as [y r]. exists (app y z). now apply wh_app.
Qed.
End Duplicators.

Import Duplicators.

Definition perpetual (t : tm unit) : bool :=
  match t with
  | app f x => treeb f && treeb x
  | _ => false
  end.

Theorem perpetual_exact t :
  perpetual t = true <-> exists f x, t = app f x /\ Tree f /\ Tree x.
Proof.
  split.
  - destruct t as [i|[] b|f x]; try discriminate.
    cbn [perpetual]. rewrite andb_true_iff, !treeb_exact.
    intro h. now exists f,x.
  - intros [f [x [-> [hf hx]]]]. cbn [perpetual].
    apply andb_true_iff. split; now apply treeb_exact.
Qed.

Lemma perpetual_tree t : perpetual t = true -> Tree t.
Proof. rewrite perpetual_exact. intros [f [x [-> [hf hx]]]]. now constructor. Qed.

Theorem perpetual_closed t : perpetual t = true -> scoped 0 t.
Proof. intro h. exact (tree_closed (perpetual_tree h)). Qed.

(** Even a contraction away from the head preserves a nontrivial tree.
    The root case replaces every variable by the argument tree. *)
Lemma perpetual_beta t u : @Arrows.step unit t u -> Tree t -> perpetual u = true.
Proof.
  induction 1 as [ [] b x | [] b c s _ | f g x _ ih | f x y _ ih ];
    intro ht; inversion ht; subst.
  - match goal with h : Tree (lam _ _) |- _ => inversion h; subst end.
    cbn [sub perpetual]. apply andb_true_iff. split; apply treeb_exact;
      apply replace_body; assumption.
  - exfalso. eapply body_inert; [|exact s]. now constructor.
  - apply perpetual_exact. exists g,x. split; [reflexivity|].
    split; [apply perpetual_tree, ih|]; assumption.
  - apply perpetual_exact. exists f,y. split; [reflexivity|].
    split; [|apply perpetual_tree, ih]; assumption.
Qed.

Theorem perpetual_step t u : perpetual t = true -> wh_step t u -> perpetual u = true.
Proof.
  intros h s. apply perpetual_beta with (t:=t); [|now apply perpetual_tree].
  clear h. induction s; [apply beta|now apply Arrows.left].
Qed.

Theorem perpetual_progress t : perpetual t = true -> exists u, wh_step t u.
Proof.
  rewrite perpetual_exact. intros [f [x [-> [hf _]]]]. exact (wh_progress hf x).
Qed.

Theorem perpetual_sound t : perpetual t = true -> ~ wh_halts t.
Proof.
  intros h [u [path normal]].
  assert (perpetual u = true) as hu.
  { clear normal. induction path as [|a b _ ih r]; [exact h|exact (perpetual_step ih r)]. }
  destruct (perpetual_progress hu) as [v r]. exact (normal v r).
Qed.

Definition triple_left := lam tt (app (app (var 0) (var 0)) (var 0)).
Definition triple_right := lam tt (app (var 0) (app (var 0) (var 0))).

Corollary five_diverge :
  ~ wh_halts omega /\
  ~ wh_halts (app dup triple_left) /\ ~ wh_halts (app dup triple_right) /\
  ~ wh_halts (app triple_left dup) /\ ~ wh_halts (app triple_right dup).
Proof. repeat split; apply perpetual_sound; reflexivity. Qed.

Print Assumptions Duplicators.copies_exact.
Print Assumptions Duplicators.treeb_exact.
Print Assumptions Duplicators.body_scoped.
Print Assumptions Duplicators.tree_closed.
Print Assumptions Duplicators.replace_body.
Print Assumptions Duplicators.body_inert.
Print Assumptions Duplicators.wh_progress.
Print Assumptions perpetual_exact.
Print Assumptions perpetual_tree.
Print Assumptions perpetual_closed.
Print Assumptions perpetual_beta.
Print Assumptions perpetual_step.
Print Assumptions perpetual_progress.
Print Assumptions perpetual_sound.
Print Assumptions five_diverge.
