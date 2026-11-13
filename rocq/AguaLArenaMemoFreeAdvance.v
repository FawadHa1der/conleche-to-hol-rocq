(** Real local updates of the free-slot search used by memo growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoFreeCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoFreeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeAdvance.
Definition memoFreeNext s := setLoc (setLoc s 4 (probeNext (locals s 8) (locals s 4))) 9 (add (locals s 9) (W 1)).
Theorem memo_free_advance p k s : step p k memoFreeAdvance s=Ok(Normal,memoFreeNext s).
Proof.
  unfold memoFreeAdvance,memoFreeNext,probeNext;cbn [step evalE evalCmp bind setLoc heap locals Nat.eqb evalBin].
  destruct (U (W (U (locals s 4)+U (W 1)))<?U (locals s 8));reflexivity.
Qed.
Theorem memo_free_next_heap s : heap (memoFreeNext s)=heap s. Proof. reflexivity. Qed.
Theorem memo_free_next_cursor s : locals (memoFreeNext s) 4=probeNext (locals s 8) (locals s 4). Proof. reflexivity. Qed.
Theorem memo_free_next_depth s : locals (memoFreeNext s) 9=add (locals s 9) (W 1). Proof. reflexivity. Qed.
Theorem memo_free_next_other s x : x<>4%nat -> x<>9%nat -> locals (memoFreeNext s) x=locals s x.
Proof. intros X Y;unfold memoFreeNext;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity. Qed.
Print Assumptions memo_free_advance.
End AguaLArenaMemoFreeAdvance.
