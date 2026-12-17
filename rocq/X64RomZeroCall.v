(** The nullary call following the returned ls handle.
    Width rejection, exhaustion and callee entry are disjoint cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomLsBytes X64RomZeroBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomLsBytes X64RomZeroBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomZeroCall.

Definition ZeroRejected b G h d s := GuardRejected b G h 1 d s.
Definition ZeroExhausted b G h d s := GuardExhausted b G h 1 false d s.
Definition ZeroEntry b G h d s :=
  ReservedEntry b G h 1 false (internZeroPC b) (afterZero b) d s.
Definition ZeroTransfer b G h d ticks s :=
  (ticks = 4%nat /\ ZeroRejected b G h d s) \/
  (ticks = 6%nat /\ ZeroExhausted b G h d s) \/
  (ticks = 7%nat /\ ZeroEntry b G h d s).

Theorem zero_transfer b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterLs b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    ZeroTransfer b G h (machine u) ticks s.
Proof.
  exact (reserved_transfer b (afterLs b) zeroOctets 1 false (internZeroPC b) G h u
    ltac:(lia) (zero_slice b) (zero_rows b)).
Qed.

Theorem zero_restored b G h d s u :
  LayoutOk G -> StackSize G -> ZeroEntry b G h d s ->
  TPost G 0 (machine s) u -> ReservedRestored G 1 d u.
Proof.
  exact (reserved_restored b G h 1 false (internZeroPC b) (afterZero b) d s u ltac:(lia)).
Qed.

End X64RomZeroCall.
