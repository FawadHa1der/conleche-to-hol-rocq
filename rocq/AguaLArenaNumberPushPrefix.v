(** The complete checked numeric-name append prefix is the exact two-word
    logical append memory, with capacity and preserved result index derived. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaNumberPushCode AguaLArenaNumberPushHead
  AguaLArenaNumberPushSlot AguaLArenaNumberPushInsert AguaLArenaNumberPushMemory AguaLArenaNumberPushRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaGrowHash AguaLArenaNumberPushCode AguaLArenaNumberPushHead
  AguaLArenaNumberPushSlot AguaLArenaNumberPushInsert AguaLArenaNumberPushMemory AguaLArenaNumberPushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushPrefix.
Local Opaque U W.
Theorem number_push_prefix p k tail s r final :
  step p k (numberPushHead (numberPushInsert tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord (constructorSchema CNum) (heap s) (locals s 0) [locals s 1;locals s 2]
    (locals s 3) (count (constructorSchema CNum) (heap s) (locals s 0)) (fnvPair (locals s 1) (locals s 2)) /\
    locals mid 0=locals s 0 /\ locals mid 4=count (constructorSchema CNum) (heap s) (locals s 0) /\
    PushRoom (constructorSchema CNum) (heap s) (locals s 0) /\ step p k tail mid=Ok (r,final).
Proof.
  intro Run; destruct (number_push_head p k _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (C:count (constructorSchema CNum) (heap s) (locals s 0)=c).
  { unfold count,readWord,getD; cbn [constructorSchema countAddress]; rewrite Count; reflexivity. }
  destruct (number_push_insert p k _ (numberPushHeadState s c g) r final Writes)
    as [offset [generation [Offset [Generation Tail]]]].
  exists (numberPushInsertState (numberPushHeadState s c g) offset generation); split.
  - rewrite C; apply number_push_memory; assumption.
  - split; [reflexivity|]; split; [now rewrite C|]; split; [|exact Tail].
    apply number_push_room; rewrite C; apply Z.leb_gt in Cap,Room;
      [exact Cap|exact Room].
Qed.
Print Assumptions number_push_prefix.
End AguaLArenaNumberPushPrefix.
