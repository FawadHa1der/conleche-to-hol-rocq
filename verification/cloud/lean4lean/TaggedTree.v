(** A faithful observation for the entire nondependent Π language on
    Sort u and ⊥ (itself a dependent Π). All tags are expressed by LeanPort
    terms. Equality is concluded on the original expressions. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary Continuation Propagation.
Import ListNotations.
Set Implicit Arguments.

Inductive Tree : Type :=
| Bot : Tree
| Leaf : VLevel -> Tree
| Arrow : Tree -> Tree -> Tree.

Fixpoint treeExpr (t : Tree) : VExpr :=
  match t with
  | Bot => bottom_term
  | Leaf u => VSort u
  | Arrow a b => VForallE (treeExpr a) (treeExpr b)
  end.

Fixpoint treeLevel (t : Tree) : VLevel :=
  match t with
  | Bot => VLZero
  | Leaf u => VLSucc u
  | Arrow a b => VLIMax (treeLevel a) (treeLevel b)
  end.

Fixpoint treeWF (U : nat) (t : Tree) : Prop :=
  match t with
  | Bot => True
  | Leaf u => vlevel_wf U u
  | Arrow a b => treeWF U a /\ treeWF U b
  end.

Definition mark (a : VExpr) := observe (predicates bottom_term) a.

Fixpoint treeObserved (t : Tree) : VExpr :=
  match t with
  | Bot => mark bottom_term
  | Leaf u => mark (VSort u)
  | Arrow a b => observe (treeObserved a) (treeObserved b)
  end.

Lemma bot_any (env : VEnv) (U : nat) (G : list VExpr) :
  VHasType env U G bottom_term (VSort VLZero).
Proof.
  unfold VHasType.
  eapply VDF_defeqDF with (A := VSort (VLIMax (VLSucc VLZero) VLZero))
                        (u := VLSucc (VLIMax (VLSucc VLZero) VLZero)).
  - apply VDF_sortDF; [simpl; auto | exact I | intro ls; reflexivity].
  - apply VHasType_forallE; [apply VHasType_sort; exact I |].
    apply VHasType_bvar. exact (VLookupZero (VSort VLZero) G).
Qed.

Lemma treeObserved_typed (env : VEnv) (U : nat) (G : list VExpr) (t : Tree) :
  treeWF U t -> VIsType env U G (treeObserved t).
Proof.
  revert G. induction t as [|u | a IHa b IHb]; intros G H.
  - eexists. eapply observe_typed; [eapply predicates_typed |]; apply bot_any.
  - eexists. eapply observe_typed; [eapply predicates_typed, bot_any |].
    apply VHasType_sort. exact H.
  - destruct H as [Ha Hb].
    destruct (IHa G Ha) as [u Hu].
    destruct (IHb (treeObserved a :: G) Hb) as [v Hv].
    eexists. exact (observe_typed Hu Hv).
Qed.

Section Recover.
Context {V : Type} `{ST : SetTheory V}.

Definition wrap (A B : V) := observeSpace A (fun _ => B).

Fixpoint treeValue (ls : list nat) (t : Tree) : V :=
  match t with
  | Bot => wrap unitSet empty
  | Leaf u => wrap unitSet (typeU (vlevel_eval ls u))
  | Arrow a b => wrap (treeValue ls a) (treeValue ls b)
  end.

Lemma tree_reads (ls : list nat) (rho : nat -> V) (t : Tree) :
  Reads ls rho (treeObserved t) (treeValue ls t).
Proof.
  assert (Hm : forall r, Reads ls r (predicates bottom_term) unitSet).
  { intro r. rewrite <- pred_empty. apply predicates_read. apply bottom_value. }
  revert rho. induction t as [| u | a IHa b IHb]; intro rho; cbn [treeValue treeObserved];
    unfold wrap; apply observe_reads.
  - apply Hm.
  - intro x. apply bottom_value.
  - apply Hm.
  - intro x. apply read_sort.
  - apply IHa.
  - intro x. apply IHb.
Qed.

Lemma wrap_live {A B : V} : A <> empty ->
  wrap A B <> empty /\ wrap A B <> unitSet.
Proof.
  intro H. split.
  - exact (rich_occupied (A := A) (double_rich (fun _ => B))).
  - intro He. apply H. exact (rich_unit_domain (double_rich (fun _ => B)) He).
Qed.

(** Every transformed subtree is inhabited, even the one for ⊥.
    In particular, no transformed subtree can be confused with the tag. *)
Lemma tree_live (ls : list nat) (t : Tree) :
  treeValue ls t <> empty /\ treeValue ls t <> unitSet.
Proof.
  induction t as [|u|a IHa b IHb]; apply wrap_live.
  - exact unitSet_ne_empty.
  - exact unitSet_ne_empty.
  - exact (proj1 IHa).
Qed.

Lemma wrap_components {A B C D : V} :
  A <> empty -> wrap A B = wrap C D -> A = C /\ B = D.
Proof.
  intros Hne He. unfold wrap in He. apply observe_exact in He.
  destruct He as [HA HB]. split; [exact HA |].
  destruct (classic_em (exists x, x ∈ˢ A)) as [[x Hx] | H].
  - exact (HB x Hx).
  - exfalso. apply Hne. apply ext. intro z. split; intro Hz; exfalso.
    + apply H. exists z. exact Hz.
    + exact (not_mem_empty Hz).
Qed.

Lemma leaf_not_arrow (ls : list nat) (X : V) (a b : Tree) :
  wrap unitSet X <> treeValue ls (Arrow a b).
Proof.
  intro H. cbn [treeValue] in H.
  apply (proj2 (tree_live ls a)). symmetry.
  exact (proj1 (wrap_components unitSet_ne_empty H)).
Qed.

Lemma bot_not_leaf (ls : list nat) (u : VLevel) :
  treeValue ls Bot <> treeValue ls (Leaf u).
Proof.
  intro H. cbn [treeValue] in H.
  pose proof (proj2 (wrap_components unitSet_ne_empty H)) as He.
  pose proof (empty_mem_typeU (vlevel_eval ls u)) as Hm.
  rewrite <- He in Hm. exact (not_mem_empty Hm).
Qed.

Theorem tree_reflection (env : VEnv) (U : nat) (G : list VExpr) (t s : Tree) :
  treeWF U t -> treeWF U s ->
  (forall ls, treeValue ls t = treeValue ls s) ->
  VIsDefEq env U G (treeExpr t) (treeExpr s) (VSort (treeLevel t)).
Proof.
  revert G s. induction t as [| u | a IHa b IHb]; intros G [| v | c d] Ht Hs H.
  - exact (bot_any env U G).
  - exfalso. exact (bot_not_leaf [] v (H [])).
  - exfalso. exact (leaf_not_arrow [] empty c d (H [])).
  - exfalso. exact (bot_not_leaf [] u (eq_sym (H []))).
  - apply VDF_sortDF; [exact Ht | exact Hs |].
    apply (proj1 (sort_reflection u v)). intro ls.
    specialize (H ls). cbn [treeValue] in H.
    exact (proj2 (wrap_components unitSet_ne_empty H)).
  - exfalso. exact (leaf_not_arrow [] _ c d (H [])).
  - exfalso. exact (leaf_not_arrow [] empty a b (eq_sym (H []))).
  - exfalso. exact (leaf_not_arrow [] _ a b (eq_sym (H []))).
  - destruct Ht as [Ha Hb]. destruct Hs as [Hc Hd].
    assert (Hp : forall ls, treeValue ls a = treeValue ls c /\
                            treeValue ls b = treeValue ls d).
    { intro ls. specialize (H ls). cbn [treeValue] in H.
      exact (wrap_components (proj1 (tree_live ls a)) H). }
    apply VDF_forallEDF.
    + apply IHa; [exact Ha | exact Hc |]. intro ls. exact (proj1 (Hp ls)).
    + apply IHb; [exact Hb | exact Hd |]. intro ls. exact (proj2 (Hp ls)).
Qed.

End Recover.

Print Assumptions treeObserved_typed.
Print Assumptions tree_reads.
Print Assumptions tree_live.
Print Assumptions tree_reflection.
