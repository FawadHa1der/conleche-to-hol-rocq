(** A checked physical column append realizes the logical derived-list
    append and preserves every earlier row. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaTable AguaLArenaColumns
  AguaLArenaAppendTable AguaLArenaWriteRecordValue.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaTable AguaLArenaColumns
  AguaLArenaAppendTable AguaLArenaWriteRecordValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnAppend.
Local Opaque U W.
Theorem column_append A I D fallback arr f m tier (tb:table A I D) eq key dd handle c :
  ColumnRelation A I D fallback arr f m tier tb -> U c=Z.of_nat (List.length (nodes tb)) ->
  bound c (words m (tierA arr tier))=true ->
  ColumnRelation A I D fallback arr f (set64 m (tierA arr tier) c (f dd)) tier (push eq tb key dd handle).
Proof.
  intros [Length Column] Count Inside; unfold ColumnRelation,DerivedRelation; split.
  - cbn [push derived nodes]; rewrite !app_length,Length; reflexivity.
  - intros j a At; cbn [push nodes] in At.
    destruct (node_push_cases A (nodes tb) key j a At) as [[J Old]|[Last Same]].
    + assert (Different:c<>W (Z.of_nat j)).
      { intro Equal; apply (f_equal U) in Equal; rewrite U_W,Z.mod_small in Equal.
        - rewrite Count in Equal; lia.
        - pose proof (U_range c); lia. }
      rewrite read_word_set64_index by exact Different.
      unfold derivedAt; cbn [push derived]; rewrite app_nth1 by lia; exact (Column j a Old).
    + subst j a; unfold derivedAt; cbn [push derived]; rewrite app_nth2 by lia.
      rewrite Length,Nat.sub_diag; cbn [nth].
      replace (W (Z.of_nat (List.length (nodes tb)))) with c by (rewrite <-Count; symmetry; apply W_U).
      apply read_word_here; exact Inside.
Qed.
Theorem column_observe A I D fallback arr f m mf tier tb :
  words mf (tierA arr tier)=words m (tierA arr tier) ->
  ColumnRelation A I D fallback arr f m tier tb -> ColumnRelation A I D fallback arr f mf tier tb.
Proof.
  intros Words [Length Relation]; split; [exact Length|].
  intros i a At; unfold readWord; rewrite Words; exact (Relation i a At).
Qed.
Print Assumptions column_append.
End AguaLArenaColumnAppend.
