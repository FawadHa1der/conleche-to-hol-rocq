(** The actual stackTable deliberately excludes the external entry. Thus
    the entry never needs an assumed unchecked-callee stack allowance. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool NArith.NArith.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames
  AguaLFunctionAllocation AguaLCompileFunction AguaLCompileContext AguaLNoCallFunctionComplete.
Import ListNotations AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames
  AguaLFunctionAllocation AguaLCompileFunction AguaLCompileContext AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLEntryStack.
Lemma skipped_name_other entry f fd : skipsCheck entry f fd=true -> nameCode f<>nameCode entry.
Proof.
  unfold skipsCheck; rewrite !andb_true_iff; intros [[Other _] _] Eq.
  apply name_code_injective in Eq; subst f; rewrite String.eqb_refl in Other; discriminate.
Qed.
Lemma stack_tree_entry_absent entry p t : stackTree entry p=Some t -> treeFind (nameCode entry) t=None.
Proof.
  revert t; induction p as [|[f fd] p IH]; intros t Built; cbn [stackTree] in Built.
  - inversion Built; reflexivity.
  - destruct (stackTree entry p) as [tail|] eqn:Tail; [|discriminate].
    destruct (skipsCheck entry f fd) eqn:Skip.
    + rewrite (@tree_insert_other tail (nameCode f) _ t (nameCode entry) (@skipped_name_other entry f fd Skip) Built).
      apply IH; reflexivity.
    + inversion Built; subst t; apply IH; reflexivity.
Qed.
Theorem stack_table_entry_absent entry p : treeFind (nameCode entry) (stackTable entry p)=None.
Proof. unfold stackTable; destruct (stackTree entry p) as [t|] eqn:Built; [eapply stack_tree_entry_absent,Built|reflexivity]. Qed.
Theorem entry_frame_checked c p entry F : frameUnchecked c (stackTable entry p) entry F=false.
Proof. unfold frameUnchecked; rewrite stack_table_entry_absent; cbn [optionNatEq]; apply andb_false_r. Qed.
Theorem entry_unchecked_space G c p entry fd d : UncheckedSpace G c (stackTable entry p) entry fd d.
Proof. intros _ Selected; rewrite entry_frame_checked in Selected; discriminate. Qed.
Print Assumptions entry_unchecked_space.
End AguaLEntryStack.
