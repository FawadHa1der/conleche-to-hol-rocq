(** Closed nondependent Π/sort trees with universe parameters.
    Only the observer interprets a Π via double predicates. The
    declarative equality at the end is for the original terms. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary Continuation.
Import ListNotations.
Set Implicit Arguments.

Inductive Tree : Type :=
| Leaf : VLevel -> Tree
| Arrow : Tree -> Tree -> Tree.

Fixpoint treeExpr (t : Tree) : VExpr :=
  match t with
  | Leaf u => VSort u
  | Arrow a b => VForallE (treeExpr a) (treeExpr b)
  end.

Fixpoint treeObserved (t : Tree) : VExpr :=
  match t with
  | Leaf u => VSort u
  | Arrow a b => observe (treeObserved a) (treeObserved b)
  end.

Fixpoint treeLevel (t : Tree) : VLevel :=
  match t with
  | Leaf u => VLSucc u
  | Arrow a b => VLIMax (treeLevel a) (treeLevel b)
  end.

Fixpoint treeWF (U : nat) (t : Tree) : Prop :=
  match t with
  | Leaf u => vlevel_wf U u
  | Arrow a b => treeWF U a /\ treeWF U b
  end.

Fixpoint sameShape (t s : Tree) : Prop :=
  match t, s with
  | Leaf _, Leaf _ => True
  | Arrow a b, Arrow c d => sameShape a c /\ sameShape b d
  | _, _ => False
  end.

Lemma treeObserved_typed (env : VEnv) (U : nat) (G : list VExpr) (t : Tree) :
  treeWF U t -> VIsType env U G (treeObserved t).
Proof.
  revert G. induction t as [u | a IHa b IHb]; intros G H.
  - exists (VLSucc u). apply VHasType_sort. exact H.
  - destruct H as [Ha Hb].
    destruct (IHa G Ha) as [u Hu].
    destruct (IHb (treeObserved a :: G) Hb) as [v Hv].
    eexists. exact (observe_typed Hu Hv).
Qed.

Section Recover.
Context {V : Type} `{ST : SetTheory V}.

Fixpoint treeValue (ls : list nat) (t : Tree) : V :=
  match t with
  | Leaf u => typeU (vlevel_eval ls u)
  | Arrow a b => observeSpace (treeValue ls a) (fun _ => treeValue ls b)
  end.

Lemma tree_reads (ls : list nat) (rho : nat -> V) (t : Tree) :
  Reads ls rho (treeObserved t) (treeValue ls t).
Proof.
  revert rho. induction t as [u | a IHa b IHb]; intro rho.
  - exact (read_sort ls rho u).
  - apply observe_reads; [apply IHa | intro x; apply IHb].
Qed.

(** Crucially this is about the transformed domain, not the original.
    In particular we can recover every constant codomain. *)
Lemma tree_occupied (ls : list nat) (t : Tree) :
  exists x, x ∈ˢ treeValue ls t.
Proof.
  destruct t as [u | a b].
  - exists empty. apply empty_mem_typeU.
  - destruct (classic_em (exists x, x ∈ˢ treeValue ls (Arrow a b))) as [H | H].
    + exact H.
    + exfalso. apply (rich_occupied (A := treeValue ls a)
                        (double_rich (fun _ => treeValue ls b))).
      apply ext. intro z. split; intro Hz; exfalso.
      * apply H. exists z. exact Hz.
      * exact (not_mem_empty Hz).
Qed.

Lemma arrow_components (ls : list nat) (a b c d : Tree) :
  treeValue ls (Arrow a b) = treeValue ls (Arrow c d) ->
  treeValue ls a = treeValue ls c /\ treeValue ls b = treeValue ls d.
Proof.
  intro H. cbn [treeValue] in H. apply observe_exact in H.
  destruct H as [HA HB]. split; [exact HA |].
  destruct (tree_occupied ls a) as [x Hx]. exact (HB x Hx).
Qed.

Theorem tree_reflection (env : VEnv) (U : nat) (G : list VExpr) (t s : Tree) :
  sameShape t s -> treeWF U t -> treeWF U s ->
  (forall ls, treeValue ls t = treeValue ls s) ->
  VIsDefEq env U G (treeExpr t) (treeExpr s) (VSort (treeLevel t)).
Proof.
  revert G s. induction t as [u | a IHa b IHb]; intros G [v | c d] Hshape Ht Hs H;
    try (exact (False_rect _ Hshape)).
  - apply VDF_sortDF; [exact Ht | exact Hs |].
    exact (proj1 (sort_reflection u v) H).
  - destruct Hshape as [Hac Hbd]. destruct Ht as [Ha Hb]. destruct Hs as [Hc Hd].
    apply VDF_forallEDF.
    + apply IHa; [exact Hac | exact Ha | exact Hc |].
      intro ls. exact (proj1 (@arrow_components ls a b c d (H ls))).
    + apply IHb; [exact Hbd | exact Hb | exact Hd |].
      intro ls. exact (proj2 (@arrow_components ls a b c d (H ls))).
Qed.

End Recover.

Print Assumptions treeObserved_typed.
Print Assumptions tree_reads.
Print Assumptions tree_occupied.
Print Assumptions tree_reflection.
