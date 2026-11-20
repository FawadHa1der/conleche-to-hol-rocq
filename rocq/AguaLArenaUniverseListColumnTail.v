(** A real column write followed by optional full growth realizes the
    logical column append and preserves the other tier's column. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaTable AguaLArenaColumns AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnAppend AguaLArenaColumnAppendFrame AguaLArenaUniverseListPushCode AguaLArenaUniverseListGrowthFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaTable AguaLArenaColumns AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnAppend AguaLArenaColumnAppendFrame AguaLArenaUniverseListPushCode AguaLArenaUniverseListGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListColumnTail.
Theorem universe_list_column_tail_relation p fuel A I D fallback schema f cond s r final tb other otherTable eq key dd handle :
  SchemaWF schema -> 58%nat<>recordArray schema -> 58%nat<>slotArray schema ->
  TierLayout schema (heap s) (locals s 0) ->
  ColumnRelation A I D fallback 58 f (heap s) (locals s 0) tb ->
  ColumnRelation A I D fallback 58 f (heap s) other otherTable ->
  U (locals s 5)=Z.of_nat (List.length (nodes tb)) -> locals s 7=f dd ->
  tierA 58 other<>tierA 58 (locals s 0) ->
  step p (exec p fuel) (Seq universeListPushColumn
    (Seq (Ite cond (mapS (lvF 13) (growCode (slotArray schema) Fingerprint)) Skip) (Return [Var 5]))) s=Ok (r,final) ->
  ColumnRelation A I D fallback 58 f (heap final) (locals s 0) (push eq tb key dd handle) /\
  ColumnRelation A I D fallback 58 f (heap final) other otherTable.
Proof.
  intros WF R S Layout Own Other Count Value Different Run.
  destruct (universe_list_column_tail_arrays p fuel schema cond s r final WF R S Layout Run) as [Inside Arrays].
  split.
  - eapply column_observe; [apply Arrays|]. rewrite Value.
    exact (column_append A I D fallback 58 f (heap s) (locals s 0) tb eq key dd handle (locals s 5) Own Count Inside).
  - eapply column_observe; [apply Arrays|].
    exact (column_write_other A I D fallback (heap s) 58 f (locals s 0) other (locals s 5) (locals s 7) otherTable Different Other).
Qed.
Print Assumptions universe_list_column_tail_relation.
End AguaLArenaUniverseListColumnTail.
