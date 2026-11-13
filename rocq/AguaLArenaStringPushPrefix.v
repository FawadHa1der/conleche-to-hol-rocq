(** The complete checked string-name append prefix is the exact four-word
    logical append memory, with capacity and preserved result index derived. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaStringPushCode AguaLArenaStringPushHead
  AguaLArenaStringPushSlot AguaLArenaStringPushInsert AguaLArenaStringPushMemory AguaLArenaStringPushRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaStringPushCode AguaLArenaStringPushHead
  AguaLArenaStringPushSlot AguaLArenaStringPushInsert AguaLArenaStringPushMemory AguaLArenaStringPushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushPrefix.
Local Opaque U W.
Theorem string_push_prefix p k tail s r final :
  step p k (stringPushHead (stringPushInsert tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord (constructorSchema CStr) (heap s) (locals s 0) [locals s 1;locals s 2;locals s 3;locals s 4]
    (locals s 5) (count (constructorSchema CStr) (heap s) (locals s 0)) (locals s 4) /\
    locals mid 0=locals s 0 /\ locals mid 6=count (constructorSchema CStr) (heap s) (locals s 0) /\
    PushRoom (constructorSchema CStr) (heap s) (locals s 0) /\ step p k tail mid=Ok (r,final).
Proof.
  intro Run; destruct (string_push_head p k _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (C:count (constructorSchema CStr) (heap s) (locals s 0)=c).
  { unfold count,readWord,getD; cbn [constructorSchema countAddress]; rewrite Count; reflexivity. }
  destruct (string_push_insert p k _ (stringPushHeadState s c g) r final Writes)
    as [offset [generation [Offset [Generation Tail]]]].
  exists (stringPushInsertState (stringPushHeadState s c g) offset generation); split.
  - rewrite C; apply string_push_memory; assumption.
  - split; [reflexivity|]; split; [now rewrite C|]; split; [|exact Tail].
    apply string_push_room; rewrite C; [apply Z.leb_gt in Cap;exact Cap|apply Z.ltb_ge in Room;exact Room].
Qed.
Print Assumptions string_push_prefix.
End AguaLArenaStringPushPrefix.
