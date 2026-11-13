(** Exact evaluation of the free-slot hash prefix and checked finish. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoFreeCode AguaLArenaMemoFreeState.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoFreeCode AguaLArenaMemoFreeState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreePrepare.
Theorem memo_free_hash p k s : step p k memoFreeHash s=Ok(Normal,memoFreeStart s).
Proof. unfold memoFreeHash,memoFreeStart;cbn [step evalE evalBin bind setLoc heap locals Nat.eqb];reflexivity. Qed.
Local Opaque U W add mul evalBin memoFreeLoop memoFreeFinish.
Theorem memo_free_prepared p k array s :
  step p k (memoFreeBlock array) s=
  step p k (Seq (memoFreeLoop array) memoFreeFinish) (memoFreeStart s).
Proof. unfold memoFreeBlock,memoFreeStart;cbn [step evalE bind setLoc heap locals Nat.eqb];reflexivity. Qed.
Local Transparent memoFreeFinish.
Theorem memo_free_finish p k s r final : step p k memoFreeFinish s=Ok(r,final) ->
  r=Normal /\ U (locals s 9)<U (locals s 8) /\ final=setLoc s 4 (add (locals s 7) (locals s 4)).
Proof.
  intro Run;unfold memoFreeFinish in Run;cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 8)<=?U (locals s 9)) eqn:Full;cbn [step evalE bind] in Run;[discriminate|].
  injection Run as Signal State;subst r final;split;[reflexivity|split;[apply Z.leb_gt;exact Full|reflexivity]].
Qed.
Print Assumptions memo_free_prepared.
Print Assumptions memo_free_finish.
End AguaLArenaMemoFreePrepare.
