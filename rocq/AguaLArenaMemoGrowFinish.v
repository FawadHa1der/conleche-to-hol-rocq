(** The header/control stores and final incoming-key search compose without
    assuming any array framing or free-slot result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowTail AguaLArenaMemoGrowIncoming.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowTail AguaLArenaMemoGrowIncoming.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowFinish.
Theorem memo_grow_finish p fuel schema s r final : step p (exec p fuel) (memoGrowTail schema) s=Ok(r,final) ->
  r=Normal /\ heap final=memoGrowMemory schema (heap s) (locals s 6) (locals s 7) (locals s 8) (locals s 5) /\
  (forall x,(x<9)%nat -> x<>4%nat -> locals final x=locals s x) /\
  memoSlotProbe (memoArray schema) (heap final) (locals s 0) (locals s 1) (locals s 6) (locals s 7) (locals s 8)=
    [W 0;locals final 4;locals final 9].
Proof.
  intro Run;apply memo_grow_tail_prepared in Run.
  destruct (memo_grow_incoming p fuel (memoArray schema)
    (setHeap s (memoGrowMemory schema (heap s) (locals s 6) (locals s 7) (locals s 8) (locals s 5))) r final Run)
    as [Signal [Memory [Fields Model]]].
  split;[exact Signal|split;[exact Memory|split;[exact Fields|]]].
  rewrite Memory;exact Model.
Qed.
Print Assumptions memo_grow_finish.
End AguaLArenaMemoGrowFinish.
