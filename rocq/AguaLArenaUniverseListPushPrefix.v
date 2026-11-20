(** The complete checked universe-list append prefix is the exact three-word
    logical append memory, with capacity and preserved result index derived. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushHead
  AguaLArenaUniverseListPushSlot AguaLArenaUniverseListPushInsert AguaLArenaUniverseListPushMemory AguaLArenaUniverseListPushRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushHead
  AguaLArenaUniverseListPushSlot AguaLArenaUniverseListPushInsert AguaLArenaUniverseListPushMemory AguaLArenaUniverseListPushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushPrefix.
Local Opaque U W.
Theorem universe_list_push_prefix p k tail s r final :
  step p k (universeListPushHead (universeListPushInsert tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord (constructorSchema CLevels) (heap s) (locals s 0) [locals s 1;locals s 2;locals s 3]
    (locals s 4) (count (constructorSchema CLevels) (heap s) (locals s 0)) (locals s 3) /\
    locals mid 0=locals s 0 /\ locals mid 5=count (constructorSchema CLevels) (heap s) (locals s 0) /\
    locals mid 7=locals s 7 /\
    PushRoom (constructorSchema CLevels) (heap s) (locals s 0) /\ step p k tail mid=Ok (r,final).
Proof.
  intro Run; destruct (universe_list_push_head p k _ s r final Run)
    as [c [g [Count [Header [Cap [Room [Column Writes]]]]]]].
  assert (C:count (constructorSchema CLevels) (heap s) (locals s 0)=c).
  { unfold count,readWord,getD; cbn [constructorSchema countAddress]; rewrite Count; reflexivity. }
  destruct (universe_list_push_insert p k _ (universeListPushHeadState s c g) r final Writes)
    as [offset [generation [Offset [Generation Tail]]]].
  exists (universeListPushInsertState (universeListPushHeadState s c g) offset generation); split.
  - rewrite C; apply universe_list_push_memory; assumption.
  - split; [reflexivity|]; split; [now rewrite C|]; split; [reflexivity|]; split; [|exact Tail].
    apply universe_list_push_room; rewrite C; [apply Z.leb_gt in Cap;exact Cap|apply Z.ltb_ge in Room;exact Room].
Qed.
Print Assumptions universe_list_push_prefix.
End AguaLArenaUniverseListPushPrefix.
