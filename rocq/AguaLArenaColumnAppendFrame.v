(** The actual record/slot/count append leaves separate derived columns
    untouched; a column write leaves the other physical tier untouched. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaAppend
  AguaLArenaWriteRecord AguaLArenaColumns AguaLArenaColumnAppend.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaAppend
  AguaLArenaWriteRecord AguaLArenaColumns AguaLArenaColumnAppend.
Unset Implicit Arguments.
Module AguaLArenaColumnAppendFrame.
Theorem append_column_words schema m tier vs j c q col t :
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  words (appendRecord schema m tier vs j c q) (tierA col t)=words m (tierA col t).
Proof.
  intros C R S; apply append_array_frame; intro E; apply (f_equal arr) in E;
    cbn [tierA tier0 arr] in E; contradiction.
Qed.
Theorem append_column_relation A I D fallback schema m tier vs j c q col f t tb :
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  ColumnRelation A I D fallback col f m t tb ->
  ColumnRelation A I D fallback col f (appendRecord schema m tier vs j c q) t tb.
Proof.
  intros C R S; apply column_observe; exact (append_column_words schema m tier vs j c q col t C R S).
Qed.
Theorem column_write_other A I D fallback m col f t other i v tb :
  tierA col other<>tierA col t -> ColumnRelation A I D fallback col f m other tb ->
  ColumnRelation A I D fallback col f (set64 m (tierA col t) i v) other tb.
Proof. intros Different; apply column_observe; apply words_set64_other; exact Different. Qed.
Print Assumptions append_column_relation.
End AguaLArenaColumnAppendFrame.
