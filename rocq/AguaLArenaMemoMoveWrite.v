(** Successful checked relocation stores implement all four memory writes
    and the actual fixed-width live-count increment. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoGeometry
  AguaLArenaMemoMoveCode AguaLArenaMemoMoveMemory.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoGeometry
  AguaLArenaMemoMoveCode AguaLArenaMemoMoveMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveWrite.
Local Opaque U W add mul evalBin.
Theorem memo_move_write p k array s r final : step p k (memoMoveWrite array) s=Ok(r,final) ->
  r=Normal /\ heap final=memoMoveMemory array (heap s) (locals s 4) (locals s 6)
    (locals s 10) (locals s 11) (locals s 12) /\
  locals final 5=add (locals s 5) (W 1) /\
  (forall x,x<>5%nat -> locals final x=locals s x).
Proof.
  intro Run;unfold memoMoveWrite in Run;cbn [step evalE evalBin bind memoMoveNewIndex] in Run.
  repeat match type of Run with context [bound ?i ?xs] =>
    destruct (bound i xs) eqn:?;cbn [bind heap locals setHeap setLoc Nat.eqb] in Run;[|discriminate]
  end.
  injection Run as Signal State;subst r final;split;[reflexivity|split].
  - unfold memoMoveMemory,memoAddress;rewrite add_zero;reflexivity.
  - split;[reflexivity|intros x X;cbn [setLoc locals setHeap];rewrite (proj2 (Nat.eqb_neq _ _) X);reflexivity].
Qed.
Print Assumptions memo_move_write.
End AguaLArenaMemoMoveWrite.
