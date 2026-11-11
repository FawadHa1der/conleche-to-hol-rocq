(** The original successful push's capacity guard bounds its actual
    returned counter before any truncating handle decode is applied. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaAppendContracts
  AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix.
Import X64Words AguaL AguaLArenaSchema AguaLArenaAppendContracts
  AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushBounds.
Theorem column_word_push_index_bound p k schema col growth s r final :
  SchemaWF schema -> recordWidth schema=W 1 ->
  step p k (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col growth) s=Ok (r,final) ->
  U (count schema (heap s) (locals s 0))<nodeCapacity schema.
Proof.
  intros WF Width Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p k schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  exact (proj1 Room).
Qed.
Print Assumptions column_word_push_index_bound.
End AguaLArenaColumnWordPushBounds.
