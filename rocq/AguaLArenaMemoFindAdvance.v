(** Concrete cursor and counter updates in the stamped-memo source loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindAdvance.
Definition memoAdvanceState s := setLoc (setLoc s 4 (probeNext (locals s 2) (locals s 4))) 5 (add (locals s 5) (W 1)).
Theorem memo_find_advance p k s : step p k memoFindAdvance s=Ok (Normal,memoAdvanceState s).
Proof.
  unfold memoFindAdvance,memoAdvanceState,probeNext;cbn [step evalE evalCmp bind setLoc heap locals Nat.eqb evalBin].
  destruct (U (W (U (locals s 4)+U (W 1)))<?U (locals s 2));reflexivity.
Qed.
Theorem memo_advance_heap s : heap (memoAdvanceState s)=heap s. Proof. reflexivity. Qed.
Theorem memo_advance_cursor s : locals (memoAdvanceState s) 4=probeNext (locals s 2) (locals s 4). Proof. reflexivity. Qed.
Theorem memo_advance_counter s : locals (memoAdvanceState s) 5=add (locals s 5) (W 1). Proof. reflexivity. Qed.
Theorem memo_advance_other s x : x<>4%nat -> x<>5%nat -> locals (memoAdvanceState s) x=locals s x.
Proof. intros X Y;unfold memoAdvanceState;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity. Qed.
Print Assumptions memo_find_advance.
End AguaLArenaMemoFindAdvance.
