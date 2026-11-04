(** Insertion preserves actual treeAll checks. *)
From Stdlib Require Import Bool.Bool NArith.NArith.
From ConLeche Require Import AguaLFunctionTrees.
Import AguaLFunctionTrees.
Set Implicit Arguments.
Module AguaLFunctionTreeAll.
Theorem tree_insert_all test t key value t' : treeAll test t=true -> test key value=true ->
  treeInsert key value t=Some t' -> treeAll test t'=true.
Proof.
  revert t'; induction t as [|l IHl k v r IHr]; intros t' All Value Insert.
  - inversion Insert; subst t'; cbn [treeAll]; rewrite Value; reflexivity.
  - cbn [treeAll] in All; rewrite !andb_true_iff in All; destruct All as [[Left Here] Right].
    cbn [treeInsert] in Insert; destruct (N.ltb key k).
    + destruct (treeInsert key value l) as [l'|] eqn:L; [|discriminate].
      inversion Insert; subst t'; cbn [treeAll]; rewrite (IHl l' Left Value eq_refl),Here,Right; reflexivity.
    + destruct (N.eqb key k); [discriminate|].
      destruct (treeInsert key value r) as [r'|] eqn:R; [|discriminate].
      inversion Insert; subst t'; cbn [treeAll]; rewrite Left,Here,(IHr r' Right Value eq_refl); reflexivity.
Qed.
Print Assumptions tree_insert_all.
End AguaLFunctionTreeAll.
