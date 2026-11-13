(** Complete actual free-slot search: checked reads, duplicate rejection,
    finite looping, exhaustion rejection, and the final absolute slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreePrepare AguaLArenaMemoFreeLoop.
Import ListNotations X64Words AguaL AguaLArenaMemoFreeCode AguaLArenaMemoFreeState
  AguaLArenaMemoFreePrepare AguaLArenaMemoFreeLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeBlock.
Local Opaque U W add memoFreeLoop memoFreeFinish memoFreeStart.
Theorem memo_free_block p fuel array s r final :
  step p (exec p fuel) (memoFreeBlock array) s=Ok(r,final) ->
  r=Normal /\ heap final=heap s /\
  (forall x,x<>4%nat -> x<>9%nat -> locals final x=locals s x) /\
  memoFreeModel array s=[W 0;locals final 4;locals final 9].
Proof.
  intro Run;rewrite memo_free_prepared in Run;cbn [step] in Run.
  destruct (step p (exec p fuel) (memoFreeLoop array) (memoFreeStart s))
    as [[signal mid]|error] eqn:Loop;cbn [bind] in Run;[|discriminate].
  change (exec p (Datatypes.S fuel) (memoFreeLoop array) (memoFreeStart s)=Ok(signal,mid)) in Loop.
  destruct (memo_free_loop p (Datatypes.S fuel) array (memoFreeStart s) signal mid Loop)
    as [Signal [Memory [Locals Model]]];subst signal.
  destruct (memo_free_finish p (exec p fuel) mid r final Run) as [Signal [Less State]];subst r final.
  split;[reflexivity|split].
  - cbn [setLoc heap];rewrite Memory;apply memo_free_start_heap.
  - split.
    + intros x X Y;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(Locals x X Y).
      apply memo_free_start_other;assumption.
    + rewrite memo_free_start_model,(proj2 (Z.ltb_lt _ _) Less) in Model;exact Model.
Qed.
Print Assumptions memo_free_block.
End AguaLArenaMemoFreeBlock.
