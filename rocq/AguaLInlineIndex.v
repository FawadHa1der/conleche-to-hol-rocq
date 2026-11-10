(** The exact indexed environment selects declarations from the source
    program. Successful tree construction discharges name uniqueness. *)
From Stdlib Require Import Lists.List Strings.String NArith.NArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames
  AguaLInlinePass AguaLInlineCallerStep.
Import ListNotations AguaL AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames
  AguaLInlinePass AguaLInlineCallerStep.
Set Implicit Arguments.
Module AguaLInlineIndex.
Theorem index_tree_from_find p i tree f j : indexTreeFrom i p=Some tree ->
  treeFind (nameCode f) tree=Some j -> i<=j /\ exists fd,
  nth_error p (j-i)=Some (f,fd) /\ lookup p f=Some fd.
Proof.
  revert i tree; induction p as [|[g gd] p IH]; intros i tree Built Found.
  - cbn [indexTreeFrom] in Built; inversion Built; subst tree; discriminate.
  - cbn [indexTreeFrom] in Built.
    destruct (indexTreeFrom (i+1) p) as [tail|] eqn:Tail; [|discriminate].
    destruct (N.eq_dec (nameCode g) (nameCode f)) as [Same|Other].
    + apply name_code_injective in Same; subst g.
      rewrite (@tree_insert_find tail (nameCode f) i tree Built) in Found.
      inversion Found; subst j; split; [lia|]. exists gd; rewrite Nat.sub_diag.
      cbn [nth_error lookup]; rewrite String.eqb_refl; auto.
    + rewrite (@tree_insert_other tail (nameCode g) i tree (nameCode f) Other Built) in Found.
      destruct (IH (i+1) tail Tail Found) as [Lower [fd [At Lookup]]].
      split; [lia|]; exists fd; split.
      * replace (j-i) with (Datatypes.S (j-(i+1))) by lia; exact At.
      * cbn [lookup]; destruct (String.eqb f g) eqn:Name; [|exact Lookup].
        apply String.eqb_eq in Name; subst g; contradiction.
Qed.
Theorem indexed_environment_sound threshold tree p : indexTree p=Some tree ->
  EnvironmentSound (environmentOf threshold tree p) p.
Proof.
  intros Built f fd; unfold environmentOf.
  destruct (treeFind (nameCode f) tree) as [j|] eqn:Found; [|discriminate].
  destruct (@index_tree_from_find p 0 tree f j Built Found) as [_ [gd [At Lookup]]].
  rewrite Nat.sub_0_r in At; rewrite At.
  destruct (leafOk threshold gd); [intro H; inversion H; subst gd; exact Lookup|discriminate].
Qed.
Print Assumptions indexed_environment_sound.
End AguaLInlineIndex.
