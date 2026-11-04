(** Operational insertion laws for the actual unbalanced function-name
    trees. These require no unproved tree-order invariant. *)
From Stdlib Require Import Lists.List NArith.NArith.
From ConLeche Require Import AguaLFunctionTrees.
Import AguaLFunctionTrees.
Set Implicit Arguments.
Module AguaLFunctionTreeFacts.
Lemma tree_insert_fresh t key value t' : treeInsert key value t=Some t' -> treeFind key t=None.
Proof.
  revert t'; induction t as [|l IHl k v r IHr]; intros t' Insert; [reflexivity|].
  cbn [treeInsert] in Insert; cbn [treeFind].
  destruct (N.ltb key k) eqn:Lt; [|destruct (N.eqb key k) eqn:Eq; [discriminate|]].
  - destruct (treeInsert key value l) as [l'|] eqn:Left; [apply (IHl l'); reflexivity|discriminate].
  - destruct (treeInsert key value r) as [r'|] eqn:Right; [apply (IHr r'); reflexivity|discriminate].
Qed.
Lemma tree_insert_other t key value t' query : key<>query -> treeInsert key value t=Some t' -> treeFind query t'=treeFind query t.
Proof.
  revert t'; induction t as [|l IHl k v r IHr]; intros t' Other Insert; cbn [treeInsert] in Insert.
  - inversion Insert; subst t'; cbn [treeFind].
    destruct (N.ltb query key); [reflexivity|].
    destruct (N.eqb query key) eqn:Eq; [apply N.eqb_eq in Eq; congruence|reflexivity].
  - destruct (N.ltb key k) eqn:Lt.
    + destruct (treeInsert key value l) as [l'|] eqn:Left; [|discriminate].
      inversion Insert; subst t'; cbn [treeFind].
      destruct (N.ltb query k); [apply (IHl l'); [exact Other|reflexivity]|reflexivity].
    + destruct (N.eqb key k) eqn:Eq; [discriminate|].
      destruct (treeInsert key value r) as [r'|] eqn:Right; [|discriminate].
      inversion Insert; subst t'; cbn [treeFind].
      destruct (N.ltb query k); [reflexivity|].
      destruct (N.eqb query k); [reflexivity|apply (IHr r'); [exact Other|reflexivity]].
Qed.
Lemma tree_insert_exists t key value : treeFind key t=None -> exists t',treeInsert key value t=Some t'.
Proof.
  induction t as [|l IHl k v r IHr]; [intros; eexists; reflexivity|].
  cbn [treeFind treeInsert]; destruct (N.ltb key k).
  - intro Absent; destruct (IHl Absent) as [l' Insert]; rewrite Insert; eexists; reflexivity.
  - destruct (N.eqb key k); [discriminate|].
    intro Absent; destruct (IHr Absent) as [r' Insert]; rewrite Insert; eexists; reflexivity.
Qed.
Print Assumptions tree_insert_other.
End AguaLFunctionTreeFacts.
