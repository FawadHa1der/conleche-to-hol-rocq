(** A real column write followed by optional full growth realizes the
    logical column append and preserves the other tier's column. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaTable AguaLArenaColumns AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnAppend AguaLArenaColumnAppendFrame AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedGrowthFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaTable AguaLArenaColumns AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnAppend AguaLArenaColumnAppendFrame AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedTailRelation.
Theorem packed_column_tail_relation p fuel A I D fallback schema col f cond s r final tb other otherTable eq key dd handle :
  SchemaWF schema -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  TierLayout schema (heap s) (locals s 0) ->
  ColumnRelation A I D fallback col f (heap s) (locals s 0) tb ->
  ColumnRelation A I D fallback col f (heap s) other otherTable ->
  U (locals s 4)=Z.of_nat (List.length (nodes tb)) -> locals s 6=f dd ->
  tierA col other<>tierA col (locals s 0) ->
  step p (exec p fuel) (Seq (columnPackedWrite col)
    (Seq (Ite cond (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) Skip) (Return [Var 4]))) s=Ok (r,final) ->
  ColumnRelation A I D fallback col f (heap final) (locals s 0) (push eq tb key dd handle) /\
  ColumnRelation A I D fallback col f (heap final) other otherTable.
Proof.
  intros WF C R S Layout Own Other Count Value Different Run.
  destruct (packed_column_tail_arrays p fuel schema col cond s r final WF C R S Layout Run) as [Inside Arrays].
  split.
  - eapply column_observe; [apply Arrays|]. rewrite Value.
    exact (column_append A I D fallback col f (heap s) (locals s 0) tb eq key dd handle (locals s 4) Own Count Inside).
  - eapply column_observe; [apply Arrays|].
    exact (column_write_other A I D fallback (heap s) col f (locals s 0) other (locals s 4) (locals s 6) otherTable Different Other).
Qed.
Print Assumptions packed_column_tail_relation.
End AguaLArenaColumnPackedTailRelation.
