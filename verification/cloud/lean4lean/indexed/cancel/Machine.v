(** Weak heads for the reachable singleton theory. The major argument
    can expose a field after arbitrarily many beta and iota steps. *)
From Reach Require Export Positive.
From Stdlib Require Export List Bool Arith PeanoNat Lia.
From LeanPort Require Export Syntax SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Head : Type :=
| HSort (u : VLevel)
| HPi (A B : VExpr)
| HLam (b : VExpr)
| HB | HC | HF | HM
| HReady (f : VExpr)
| HTag (p : VExpr).

Inductive Wh : VExpr -> Head -> Prop :=
| wh_sort u : Wh (VSort u) (HSort u)
| wh_pi A B : Wh (VForallE A B) (HPi A B)
| wh_lam A b : Wh (VLam A b) (HLam b)
| wh_B : Wh B HB
| wh_C : Wh C HC
| wh_F u : Wh (VConst F [u]) HF
| wh_tag f x : Wh f HC -> Wh (VApp f x) (HTag x)
| wh_m f x : Wh f HF -> Wh (VApp f x) HM
| wh_f f x : Wh f HM -> Wh (VApp f x) (HReady x)
| wh_iota f g x p h :
  Wh f (HReady g) -> Wh x (HTag p) -> Wh (VApp g p) h -> Wh (VApp f x) h
| wh_beta f x b h :
  Wh f (HLam b) -> Wh (vinst0 b x) h -> Wh (VApp f x) h.

Lemma wh_unique t h k : Wh t h -> Wh t k -> h = k.
Proof.
  intros E. revert k. induction E; intros k E'; inversion E'; subst;
    try reflexivity;
    repeat match goal with
    | I : forall h, Wh ?t h -> ?a = h, W : Wh ?t ?b |- _ =>
      tryif constr_eq a b then fail 0 else idtac;
      let K := fresh "K" in specialize (I _ W) as K;
      clear I; inversion K; subst; clear K
    end; eauto.
Qed.

Definition Same (a b : VExpr) := forall h, Wh a h <-> Wh b h.

Lemma same_refl t : Same t t.
Proof. intros h; reflexivity. Qed.

Lemma same_sym a b : Same a b -> Same b a.
Proof. intros E h; symmetry; apply E. Qed.

Lemma same_head t t' h : Wh t h -> Wh t' h -> Same t t'.
Proof.
  intros W W' k; split; intros E.
  - rewrite (wh_unique E W); exact W'.
  - rewrite (wh_unique E W'); exact W.
Qed.

Lemma same_fwd a b h : Same a b -> Wh a h -> Wh b h.
Proof. intros E; apply E. Qed.

Lemma same_bwd a b h : Same a b -> Wh b h -> Wh a h.
Proof. intros E; apply E. Qed.

Lemma same_app f f' x : Same f f' -> Same (VApp f x) (VApp f' x).
Proof.
  intros E k; split; intros W; inversion W; subst;
    eauto using Wh, same_fwd, same_bwd.
Qed.

Lemma same_beta A b x : Same (VApp (VLam A b) x) (vinst0 b x).
Proof.
  intros h; split; intros W.
  - inversion W; subst;
      match goal with
      | H : Wh (VLam _ _) _ |- _ => inversion H; subst; assumption end.
  - eauto using Wh.
Qed.

Definition Headless t := forall h, ~ Wh t h.

Lemma same_step f g x p : Wh f (HReady g) -> Wh x (HTag p) ->
  Same (VApp f x) (VApp g p).
Proof.
  intros U V h. split.
  - intro E. inversion E; subst;
      match goal with
      | X : Wh f _ |- _ => pose proof (wh_unique U X) as K; inversion K; subst
      end.
    match goal with
    | Y : Wh x (HTag _) |- _ => pose proof (wh_unique V Y) as L; inversion L; subst
    end. assumption.
  - eauto using Wh.
Qed.

Lemma same_iota u m f p :
  Same (VApp (VApp (VApp (VConst F [u]) m) f) (VApp C p)) (VApp f p).
Proof. apply same_step; repeat constructor. Qed.

(** Observations distinguish sorts by evaluated level. In particular a
    product, including a product landing in Prop, cannot look like a sort. *)
Definition obs (ls : list nat) t n :=
  exists u, Wh t (HSort u) /\ vlevel_eval ls u = n.
Definition tag ls A B := forall n, obs ls A n <-> obs ls B n.

Lemma tag_wh ls A B : Same A B -> tag ls A B.
Proof.
  intros E n; unfold obs; split; intros [u [H <-]]; exists u;
    split; eauto using same_fwd, same_bwd.
Qed.

Lemma tag_sym ls A B : tag ls A B -> tag ls B A.
Proof. intros E n; symmetry; apply E. Qed.

Lemma tag_trans ls A B C : tag ls A B -> tag ls B C -> tag ls A C.
Proof. intros E F n; transitivity (obs ls B n); auto. Qed.

Lemma tag_pi ls A B A' B' : tag ls (VForallE A B) (VForallE A' B').
Proof. intros n; split; intros [u [W _]]; inversion W. Qed.

Lemma tag_sort ls u v : vlevel_eval ls u = vlevel_eval ls v ->
  tag ls (VSort u) (VSort v).
Proof.
  intros E n; split; intros [l [W L]]; inversion W; subst.
  - exists v; split; [constructor | symmetry; exact E].
  - exists u; split; [constructor | exact E].
Qed.

Lemma tag_sort_inv ls u v : tag ls (VSort u) (VSort v) ->
  vlevel_eval ls u = vlevel_eval ls v.
Proof.
  intros E; destruct (proj1 (E (vlevel_eval ls u))) as [v' [W L]].
  - exists u; split; [constructor | reflexivity].
  - inversion W; subst; symmetry; exact L.
Qed.

Lemma tag_no_confusion ls u A B : ~ tag ls (VSort u) (VForallE A B).
Proof.
  intros E; destruct (proj1 (E (vlevel_eval ls u))) as [v [W L]].
  - exists u; split; [constructor | reflexivity].
  - inversion W.
Qed.


(** Semantic relations are symmetric and transitive. Stability under
    computation will be indexed by a type and require a typed equality. *)
Definition Rel := VExpr -> VExpr -> Prop.
Definition Ext (R T : Rel) : Prop := forall x y, R x y <-> T x y.
Definition full : Rel := fun _ _ => True.

Record PER (R : Rel) : Prop := {
  per_sym : forall x y, R x y -> R y x;
  per_trans : forall x y z, R x y -> R y z -> R x z
}.

Lemma per_left (R : Rel) x y : PER R -> R x y -> R x x.
Proof. intros P H. eapply per_trans; [apply P|apply H|eapply per_sym; eauto]. Qed.

Lemma per_right (R : Rel) x y : PER R -> R x y -> R y y.
Proof. intros P H. eapply per_left; [apply P|eapply per_sym; eauto]. Qed.

Lemma ext_refl R : Ext R R.
Proof. intros x y; reflexivity. Qed.

Lemma ext_sym R T : Ext R T -> Ext T R.
Proof. intros E x y; symmetry; apply E. Qed.

Lemma ext_trans R T V : Ext R T -> Ext T V -> Ext R V.
Proof. intros E F x y; transitivity (T x y); auto. Qed.

Lemma per_ext R T : PER R -> Ext R T -> PER T.
Proof.
  intros P E. constructor.
  - intros x y H; apply E. eapply per_sym; [apply P|apply E; exact H].
  - intros x y z H K; apply E. eapply per_trans with (y:=y);
      [apply P|apply E; exact H|apply E; exact K].
Qed.

Lemma per_full : PER full.
Proof. constructor; unfold full; auto. Qed.

Definition arrows (R : Rel) (F : VExpr -> Rel) : Rel :=
  fun f g => forall x y, R x y -> F x (VApp f x) (VApp g y).

Print Assumptions wh_unique.
Print Assumptions same_refl.
Print Assumptions same_sym.
Print Assumptions same_head.
Print Assumptions same_fwd.
Print Assumptions same_bwd.
Print Assumptions same_app.
Print Assumptions same_beta.
Print Assumptions same_step.
Print Assumptions same_iota.
Print Assumptions tag_wh.
Print Assumptions tag_sym.
Print Assumptions tag_trans.
Print Assumptions tag_pi.
Print Assumptions tag_sort.
Print Assumptions tag_sort_inv.
Print Assumptions tag_no_confusion.
Print Assumptions per_left.
Print Assumptions per_right.
Print Assumptions ext_refl.
Print Assumptions ext_sym.
Print Assumptions ext_trans.
Print Assumptions per_ext.
Print Assumptions per_full.
