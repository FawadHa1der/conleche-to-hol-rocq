(** Hereditarily finite tags using only the small Π-closure in
    ConLeche.SetTheory. The codomain is typeU 1 itself. No common
    bound strictly below typeU 1 for all tags is needed or claimed. *)
From Stdlib Require Import String Ascii List NArith Lia.
From LeanPort Require Import Syntax SemanticModel.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary Continuation TaggedTree.
Import ListNotations.
Unset Implicit Arguments.

Inductive Tag := Z : Tag | P : Tag -> Tag -> Tag.

Fixpoint num (n : nat) : Tag :=
  match n with 0 => Z | S m => P Z (num m) end.

Lemma num_inj n m : num n = num m -> n = m.
Proof. revert m. induction n; intros [|m] h; try discriminate; [reflexivity|].
  injection h as h. now f_equal; apply IHn.
Qed.

Fixpoint letters (s : string) : Tag :=
  match s with
  | EmptyString => Z
  | String a t => P (num (nat_of_ascii a)) (letters t)
  end.

Lemma letters_inj s t : letters s = letters t -> s = t.
Proof.
  revert t. induction s as [|a s ih]; intros [|b t] h; try discriminate; [reflexivity|].
  injection h as h k. apply num_inj in h. apply (f_equal ascii_of_nat) in h.
  rewrite !ascii_nat_embedding in h. now rewrite h, (ih _ k).
Qed.

Fixpoint ident (x : name) : Tag :=
  match x with
  | NameAnon => Z
  | NameStr n s => P Z (P (ident n) (letters s))
  | NameNum n i => P (P Z Z) (P (ident n) (num (N.to_nat i)))
  end.

Lemma ident_inj x y : ident x = ident y -> x = y.
Proof.
  revert y. induction x as [|x ih s|x ih i]; intros [|y t|y j] h;
    try discriminate; [reflexivity| |].
  - injection h as h k. now rewrite (ih _ h), (letters_inj _ _ k).
  - injection h as h k. apply num_inj in k. apply N2Nat.inj in k.
    now rewrite (ih _ h), k.
Qed.

Fixpoint levelTag (l : VLevel) : Tag :=
  match l with
  | VLZero => Z
  | VLSucc u => P (num 0) (levelTag u)
  | VLMax u v => P (num 1) (P (levelTag u) (levelTag v))
  | VLIMax u v => P (num 2) (P (levelTag u) (levelTag v))
  | VLParam i => P (num 3) (num i)
  end.

Lemma levelTag_inj u v : levelTag u = levelTag v -> u = v.
Proof.
  revert v. induction u as [|u ih|u ih v jh|u ih v jh|i];
    intros [|a|a b|a b|j] h; try discriminate; [reflexivity| | | |].
  - injection h as h. now rewrite (ih _ h).
  - injection h as h k. now rewrite (ih _ h), (jh _ k).
  - injection h as h k. now rewrite (ih _ h), (jh _ k).
  - injection h as h. now rewrite (num_inj _ _ h).
Qed.

Fixpoint levelsTag (ls : list VLevel) :=
  match ls with [] => Z | l :: rest => P (levelTag l) (levelsTag rest) end.

Lemma levelsTag_inj ls ms : levelsTag ls = levelsTag ms -> ls = ms.
Proof.
  revert ms. induction ls as [|l ls ih]; intros [|m ms] h;
    try discriminate; [reflexivity|].
  injection h as h k. now rewrite (levelTag_inj _ _ h), (ih _ k).
Qed.

Fixpoint exprTag (t : VExpr) :=
  match t with
  | VBVar i => P (num 0) (num i)
  | VSort u => P (num 1) (levelTag u)
  | VConst n ls => P (num 2) (P (ident n) (levelsTag ls))
  | VApp f a => P (num 3) (P (exprTag f) (exprTag a))
  | VLam a b => P (num 4) (P (exprTag a) (exprTag b))
  | VForallE a b => P (num 5) (P (exprTag a) (exprTag b))
  end.

Lemma exprTag_inj t s : exprTag t = exprTag s -> t = s.
Proof.
  revert s. induction t as [i|u|n ls|f ih a jh|a ih b jh|a ih b jh];
    intros s h; destruct s; try discriminate.
  - injection h as h. now rewrite (num_inj _ _ h).
  - injection h as h. now rewrite (levelTag_inj _ _ h).
  - injection h as h k. now rewrite (ident_inj _ _ h), (levelsTag_inj _ _ k).
  - injection h as h k. now rewrite (ih _ h), (jh _ k).
  - injection h as h k. now rewrite (ih _ h), (jh _ k).
  - injection h as h k. now rewrite (ih _ h), (jh _ k).
Qed.

Section Small.
Context {V : Type} `{ST : SetTheory V}.

Fixpoint pack (t : Tag) : V :=
  match t with Z => unitSet | P a b => wrap (pack a) (pack b) end.

Lemma unit_small : unitSet ∈ˢ typeU 1.
Proof.
  apply mem_typeU_pos; [lia|]. split.
  - apply (univ_mono (m := 0)); [lia|exact unitSet_mem_univ_zero].
  - left. exact unitSet_mem_univ_zero.
Qed.

Lemma wrap_small x y :
  x ∈ˢ typeU 1 -> y ∈ˢ typeU 1 -> wrap x y ∈ˢ typeU 1.
Proof. intros hx hy. exact (observe_universe hx (fun _ _ => hy)). Qed.

Lemma pack_small t : pack t ∈ˢ typeU 1.
Proof. induction t; [exact unit_small|now apply wrap_small]. Qed.

Lemma pack_live t : pack t <> empty.
Proof. induction t; [exact unitSet_ne_empty|exact (proj1 (wrap_live IHt1))]. Qed.

Lemma pack_inj t s : pack t = pack s -> t = s.
Proof.
  revert s. induction t as [|a ih b jh]; intros [|c d] h.
  - reflexivity.
  - exfalso. exact (proj2 (wrap_live (pack_live c)) (eq_sym h)).
  - exfalso. exact (proj2 (wrap_live (pack_live a)) h).
  - cbn [pack] in h. destruct (wrap_components (pack_live a) h) as [ha hb].
    now rewrite (ih _ ha), (jh _ hb).
Qed.

Definition quoteExpr (t : VExpr) := pack (exprTag t).

Theorem quoteExpr_small t : quoteExpr t ∈ˢ typeU 1.
Proof. apply pack_small. Qed.

Theorem quoteExpr_inj t s : quoteExpr t = quoteExpr s -> t = s.
Proof. intro h. now apply exprTag_inj, pack_inj. Qed.

End Small.

Print Assumptions quoteExpr_small.
Print Assumptions quoteExpr_inj.
