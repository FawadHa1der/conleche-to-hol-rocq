(** The unary call following the returned succ handle.
    Width rejection, exhaustion and callee entry are disjoint cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomSuccBytes X64RomSortBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64RomPairFrame X64ReservedEntry X64ReservedCall
  X64ReservedRestore X64RomSuccBytes X64RomSortBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSortCall.

Definition SortRejected b G h d s := GuardRejected b G h 3 d s.
Definition SortExhausted b G h d s := GuardExhausted b G h 3 true d s.
Definition SortEntry b G h d s :=
  ReservedEntry b G h 3 true (internSortPC b) (afterSort b) d s.
Definition SortTransfer b G h d ticks s :=
  (ticks = 4%nat /\ SortRejected b G h d s) \/
  (ticks = 7%nat /\ SortExhausted b G h d s) \/
  (ticks = 8%nat /\ SortEntry b G h d s).

Theorem sort_transfer b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterSucc b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    SortTransfer b G h (machine u) ticks s.
Proof.
  exact (reserved_transfer b (afterSucc b) sortOctets 3 true (internSortPC b) G h u
    ltac:(lia) (sort_slice b) (sort_rows b)).
Qed.

Theorem sort_restored b G h d s u :
  LayoutOk G -> StackSize G -> SortEntry b G h d s ->
  TPost G 0 (machine s) u -> ReservedRestored G 3 d u.
Proof.
  exact (reserved_restored b G h 3 true (internSortPC b) (afterSort b) d s u ltac:(lia)).
Qed.

End X64RomSortCall.
