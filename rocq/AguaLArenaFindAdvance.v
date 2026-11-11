(** The actual source probe counter/cursor assignments and preserved locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindAdvance.
Definition advanceState s := setLoc (setLoc s 3 (probeNext (locals s 2) (locals s 3))) 4 (add (locals s 4) (W 1)).
Theorem find_advance p k s : step p k findAdvance s=Ok (Normal,advanceState s).
Proof.
  unfold findAdvance,advanceState,probeNext; cbn [step evalE evalCmp bind setLoc heap locals Nat.eqb evalBin].
  destruct (U (W (U (locals s 3)+U (W 1)))<?U (locals s 2)); reflexivity.
Qed.
Theorem advance_heap s : heap (advanceState s)=heap s. Proof. reflexivity. Qed.
Theorem advance_cursor s : locals (advanceState s) 3=probeNext (locals s 2) (locals s 3). Proof. reflexivity. Qed.
Theorem advance_counter s : locals (advanceState s) 4=add (locals s 4) (W 1). Proof. reflexivity. Qed.
Theorem advance_other s x : x<>3%nat -> x<>4%nat -> locals (advanceState s) x=locals s x.
Proof. intros X Y; unfold advanceState; cbn [setLoc locals]; rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y); reflexivity. Qed.
Print Assumptions find_advance.
End AguaLArenaFindAdvance.
