(** The unary call following the returned zero handle.
    Width rejection, exhaustion and callee entry are disjoint cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomZeroBytes X64RomSuccBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomZeroBytes X64RomSuccBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSuccCall.

Definition SuccRejected b G h d s := GuardRejected b G h 2 d s.
Definition SuccExhausted b G h d s := GuardExhausted b G h 2 true d s.
Definition SuccEntry b G h d s :=
  ReservedEntry b G h 2 true (internSuccPC b) (afterSucc b) d s.
Definition SuccTransfer b G h d ticks s :=
  (ticks = 4%nat /\ SuccRejected b G h d s) \/
  (ticks = 7%nat /\ SuccExhausted b G h d s) \/
  (ticks = 8%nat /\ SuccEntry b G h d s).

Theorem succ_transfer b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterZero b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    SuccTransfer b G h (machine u) ticks s.
Proof.
  exact (reserved_transfer b (afterZero b) succOctets 2 true (internSuccPC b) G h u
    ltac:(lia) (succ_slice b) (succ_rows b)).
Qed.

Theorem succ_restored b G h d s u :
  LayoutOk G -> StackSize G -> SuccEntry b G h d s ->
  TPost G 0 (machine s) u -> ReservedRestored G 2 d u.
Proof.
  exact (reserved_restored b G h 2 true (internSuccPC b) (afterSucc b) d s u ltac:(lia)).
Qed.

End X64RomSuccCall.
