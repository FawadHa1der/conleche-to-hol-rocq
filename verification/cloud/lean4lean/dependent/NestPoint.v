(** A variant of SepMachine with a head for an atom's point.
    This supports testing terms of a neutral computational type.

    Only empty-environment source judgments are interpreted here. Two
    otherwise unavailable forms of VConst provide target instructions,
    never new typing/equality rules in the source. The target operator
    [point] fills an open context, even a logically inconsistent one. *)
From Stdlib Require Export List Bool Arith PeanoNat Lia.
From LeanPort Require Export Syntax SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition point (A : VExpr) := VApp (VConst NameAnon []) A.

Inductive Head : Type :=
| HSort (u : VLevel)
| HPi (A B : VExpr)
| HLam (b : VExpr)
| HFill
| HAtom (u : VLevel)
| HAtomPoint
| HSection (B : VExpr).

Inductive Wh : VExpr -> Head -> Prop :=
| wh_sort u : Wh (VSort u) (HSort u)
| wh_pi A B : Wh (VForallE A B) (HPi A B)
| wh_lam A b : Wh (VLam A b) (HLam b)
| wh_fill : Wh (VConst NameAnon []) HFill
| wh_atom u : Wh (VConst NameAnon [u]) (HAtom u)
| wh_beta f x b h :
  Wh f (HLam b) -> Wh (vinst0 b x) h -> Wh (VApp f x) h
| wh_lookup f x u :
  Wh f HFill -> Wh x (HSort u) -> Wh (VApp f x) (HAtom u)
| wh_atom_point f x u :
  Wh f HFill -> Wh x (HAtom u) -> Wh (VApp f x) HAtomPoint
| wh_intro f x A B :
  Wh f HFill -> Wh x (HPi A B) -> Wh (VApp f x) (HSection B)
| wh_elim f x B h :
  Wh f (HSection B) -> Wh (point (vinst0 B x)) h -> Wh (VApp f x) h.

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

Lemma same_point a b : Same a b -> Same (point a) (point b).
Proof.
  intros E k; split; intros W; inversion W; subst;
    repeat match goal with
    | H : Wh (VConst NameAnon []) _ |- _ => inversion H; subst; clear H end;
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

Lemma same_point_pi P A B x : Wh P (HPi A B) ->
  Same (VApp (point P) x) (point (vinst0 B x)).
Proof.
  intros W h.
  assert (W' : Wh (point P) (HSection B)) by (unfold point; eauto using Wh).
  split; intros E.
  - inversion E; subst; match goal with
      | E1 : Wh (point P) _ |- _ => let K := fresh in
        pose proof (wh_unique W' E1) as K; inversion K; subst; assumption end.
  - eauto using Wh.
Qed.

(** Three type-head observations. Values at sorts retain the evaluated
    level. A product cannot look like an atom. *)
Definition obs (ls : list nat) t (n : option nat) :=
  match n with
  | Some k => exists u, Wh t (HSort u) /\ vlevel_eval ls u = k
  | None => exists u, Wh t (HAtom u)
  end.
Definition tag ls A B := forall n, obs ls A n <-> obs ls B n.

Lemma tag_wh ls A B : Same A B -> tag ls A B.
Proof.
  intros E [k|]; cbn [obs]; split.
  - intros [u [w h]]. exists u. exact (conj (same_fwd E w) h).
  - intros [u [w h]]. exists u. exact (conj (same_bwd E w) h).
  - intros [u w]. exists u. exact (same_fwd E w).
  - intros [u w]. exists u. exact (same_bwd E w).
Qed.

Lemma tag_sym ls A B : tag ls A B -> tag ls B A.
Proof. intros E n; symmetry; apply E. Qed.

Lemma tag_trans ls A B C : tag ls A B -> tag ls B C -> tag ls A C.
Proof. intros E F n; transitivity (obs ls B n); auto. Qed.

Lemma tag_pi ls A B A' B' : tag ls (VForallE A B) (VForallE A' B').
Proof.
  intros [k|]; split; first [intros [u [w _]]; inversion w |intros [u w]; inversion w].
Qed.

Lemma tag_atoms {ls t u v w} : Wh t (HAtom u) -> Wh v (HAtom w) -> tag ls t v.
Proof.
  intros ht hv [k|]; split.
  - intros [x [h _]]. discriminate (wh_unique ht h).
  - intros [x [h _]]. discriminate (wh_unique hv h).
  - intros _. now exists w.
  - intros _. now exists u.
Qed.

Lemma tag_sort ls u v : vlevel_eval ls u = vlevel_eval ls v ->
  tag ls (VSort u) (VSort v).
Proof.
  intros E [n|]; split.
  - intros [l [W L]]. inversion W; subst. exists v; split; [constructor | symmetry; exact E].
  - intros [l [W L]]. inversion W; subst. exists u; split; [constructor | exact E].
  - intros [l w]. inversion w.
  - intros [l w]. inversion w.
Qed.

Lemma tag_sort_inv ls u v : tag ls (VSort u) (VSort v) ->
  vlevel_eval ls u = vlevel_eval ls v.
Proof.
  intros E; destruct (proj1 (E (Some (vlevel_eval ls u)))) as [v' [W L]].
  - exists u; split; [constructor | reflexivity].
  - inversion W; subst; symmetry; exact L.
Qed.

Lemma tag_no_confusion ls u A B : ~ tag ls (VSort u) (VForallE A B).
Proof.
  intros E; destruct (proj1 (E (Some (vlevel_eval ls u)))) as [v [W L]].
  - exists u; split; [constructor | reflexivity].
  - inversion W.
Qed.

Lemma tag_atom_not_pi ls t u v A B :
  Wh t (HAtom u) -> Wh v (HPi A B) -> ~ tag ls t v.
Proof.
  intros ht hv h. destruct (proj1 (h None) (ex_intro _ u ht)) as [k hk].
  discriminate (wh_unique hk hv).
Qed.

Print Assumptions wh_unique.
Print Assumptions same_point_pi.
Print Assumptions tag_atom_not_pi.
