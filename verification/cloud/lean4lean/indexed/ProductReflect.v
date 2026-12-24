(** Recover both product components under all colorings. Body
    comparisons are in two different telescopes. Neither transport
    nor definitional equality of those telescopes is assumed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import ConstantGraph ProductCode.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Reflect.
Variable constants : list nat -> name -> list VLevel -> Val.
Definition graph ls :=
  ConstantGraph.denote (fun u => U 0 (shift (vlevel_eval ls u))) (constants ls).

Definition tests G A H B :=
  forall ls f, exists s t, colored G s f /\ colored H t f /\
    eqv (D (graph ls s A)) (D (graph ls t B)).

Lemma reverse G A H B : tests G A H B -> tests H B G A.
Proof.
  intros p ls f. destruct (p ls f) as (s & t & l & r & e).
  exists t,s. exact (conj r (conj l (eqv_sym e))).
Qed.

Lemma variables G i H j : ref G i -> ref H j ->
  tests G (VBVar i) H (VBVar j) -> i = j.
Proof.
  intros p q h. destruct (h [] (Nat.eqb i)) as (s & t & [_ x] & [_ y] & e).
  apply Nat.eqb_eq,(y j q). apply (proj1 (e atom)),(x i p),Nat.eqb_refl.
Qed.

Lemma sorts G u H v : tests G (VSort u) H (VSort v) -> vlevel_equiv u v.
Proof.
  intros h ls. destruct (h ls (fun _ => true)) as (s & t & _ & _ & e).
  exact (shift_inj (ranks e)).
Qed.

Lemma variable_sort G i H u : ref G i -> ~ tests G (VBVar i) H (VSort u).
Proof.
  intros p h. destruct (h [] (fun _ => false)) as (s & t & [_ x] & _ & e).
  discriminate (proj1 (x i p) (proj2 (e atom) (root _))).
Qed.

Lemma variable_product G i H A B : ref G i -> ~ tests G (VBVar i) H (VForallE A B).
Proof.
  intros p h. destruct (h [] (fun _ => false)) as (s & t & [x _] & _ & e).
  exact (proj1 (e (ty atom)) (x i p)).
Qed.

Lemma sort_product G u H A B : ~ tests G (VSort u) H (VForallE A B).
Proof.
  intro h. destruct (h [] (fun _ => false)) as (s & t & _ & _ & e).
  exact (proj1 (e atom) (root _)).
Qed.

Section Pair.
Context {G A B H P Q} (l:tree (A::G) B) (r:tree (P::H) Q).
Context (test:tests G (VForallE A B) H (VForallE P Q)).

Lemma extract ls s t : live G s -> live H t ->
  eqv (D (graph ls s (VForallE A B))) (D (graph ls t (VForallE P Q))) ->
  eqv (D (graph ls s A)) (D (graph ls t P)).
Proof.
  intros a b e z. split.
  - exact (@domain ls (constants ls) G A B s (graph ls t P)
      (fun x => graph ls (push t x) Q) l a (fun w => proj1 (e w)) z).
  - exact (@domain ls (constants ls) H P Q t (graph ls s A)
      (fun x => graph ls (push s x) B) r b (fun w => proj2 (e w)) z).
Qed.

Lemma first : tests G A H P.
Proof.
  intros ls f. destruct (test ls f) as (s & t & x & y & e).
  exists s,t. exact (conj x (conj y (extract (proj1 x) (proj1 y) e))).
Qed.

Lemma second : tests (A::G) B (P::H) Q.
Proof.
  intros ls f. destruct (test ls (fun i => f (S i))) as (s & t & x & y & e).
  pose proof (extract (proj1 x) (proj1 y) e) as dom.
  assert (finite : exists F, finite_in F (D (graph ls s A)) /\
    (large ls A \/ large ls P -> F = paint (f 0))).
  { destruct (choose ls A) as [a|na].
    - exists (paint (f 0)). split; [exact (@enough ls (constants ls) s A _ a)|auto].
    - destruct (choose ls P) as [p|np].
      + exists (paint (f 0)). split;[|auto].
        intros z m. apply (proj2 (dom z)). exact (@enough ls (constants ls) t P (f 0) p z m).
      + exists []. split;[intros z bad;inversion bad|tauto]. }
  destruct finite as [F [u w]].
  assert (v : finite_in F (D (graph ls t P))) by
    (intros z m;exact (proj1 (dom z) (u z m))).
  exists (push s (C (graph ls s A) F)),(push t (C (graph ls t P) F)).
  split; [|split].
  - apply (@up_colored G A s _ ls f x). intro high.
    rewrite (w (or_introl high)) in u |- *. exact (color u).
  - apply (@up_colored H P t _ ls f y). intro high.
    rewrite (w (or_intror high)) in v |- *. exact (color v).
  - intro z. split;intro h.
    + exact (proj2 (proj1 (e (arr F z)) (conj u h))).
    + exact (proj2 (proj2 (e (arr F z)) (conj v h))).
Qed.
End Pair.

Theorem reflect G A : tree G A -> forall H B,
  tree H B -> tests G A H B -> same A B.
Proof.
  induction 1 as [G i p|G u|G A B a ih b jh];intros H X z h;
    destruct z as [j q|v|P Q x y].
  - now rewrite (variables p q h);constructor.
  - exact (False_ind _ (variable_sort p h)).
  - exact (False_ind _ (variable_product p h)).
  - exact (False_ind _ (variable_sort q (reverse h))).
  - constructor. exact (sorts h).
  - exact (False_ind _ (sort_product h)).
  - exact (False_ind _ (variable_product q (reverse h))).
  - exact (False_ind _ (sort_product (reverse h))).
  - constructor; [exact (ih H P x (first b y h))|exact (jh _ _ y (second b y h))].
Qed.
End Reflect.

Print Assumptions reverse.
Print Assumptions variables.
Print Assumptions sorts.
Print Assumptions variable_sort.
Print Assumptions variable_product.
Print Assumptions sort_product.
Print Assumptions extract.
Print Assumptions first.
Print Assumptions second.
Print Assumptions reflect.
