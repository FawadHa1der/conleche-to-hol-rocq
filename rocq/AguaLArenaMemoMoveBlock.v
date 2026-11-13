(** Complete actual movement of one old record into a probed free slot.
    This is successful-execution refinement, retaining all source checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreeBlock AguaLArenaMemoMoveCode AguaLArenaMemoMoveMemory
  AguaLArenaMemoMoveWrite AguaLArenaMemoMovePrepare.
Import ListNotations X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreeBlock AguaLArenaMemoMoveCode AguaLArenaMemoMoveMemory
  AguaLArenaMemoMoveWrite AguaLArenaMemoMovePrepare.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveBlock.
Definition memoMoveProbe array s := memoFreeModel array (memoMoveStart array s).
Local Opaque U W add memoFreeBlock memoMoveWrite memoMoveStart.
Theorem memo_move_block p fuel array s r final :
  step p (exec p fuel) (memoMoveBlock array) s=Ok(r,final) ->
  r=Normal /\
  (forall x,(x<9)%nat -> x<>4%nat -> x<>5%nat -> locals final x=locals s x) /\
  locals final 5=add (locals s 5) (W 1) /\
  exists slot depth,memoMoveProbe array s=[W 0;slot;depth] /\ locals final 4=slot /\
    heap final=memoMoveMemory array (heap s) slot (locals s 6)
      (memoMoveRead array s 1) (memoMoveRead array s 2) (memoMoveRead array s 3).
Proof.
  intro Run;apply memo_move_prepared in Run;cbn [step] in Run.
  destruct (step p (exec p fuel) (memoFreeBlock array) (memoMoveStart array s))
    as [[signal mid]|error] eqn:Free;cbn [bind] in Run;[|discriminate].
  destruct (memo_free_block p fuel array (memoMoveStart array s) signal mid Free)
    as [Signal [Memory [Locals Model]]];subst signal.
  destruct (memo_move_write p (exec p fuel) array mid r final Run) as [Signal [Output [Count Fields]]].
  split;[exact Signal|split].
  - intros x Range X Y;rewrite Fields by exact Y;rewrite Locals by lia;apply memo_move_start_other;lia.
  - split.
    + rewrite Count,Locals by discriminate;rewrite memo_move_start_other by discriminate;reflexivity.
    + exists (locals mid 4),(locals mid 9);split;[exact Model|split].
      * apply Fields;discriminate.
      * rewrite Output,Memory,memo_move_start_heap.
        rewrite (Locals 6%nat), (Locals 10%nat), (Locals 11%nat), (Locals 12%nat) by discriminate.
        rewrite memo_move_start_other by discriminate.
        rewrite memo_move_start_key1,memo_move_start_key2,memo_move_start_value;reflexivity.
Qed.
Print Assumptions memo_move_block.
End AguaLArenaMemoMoveBlock.
