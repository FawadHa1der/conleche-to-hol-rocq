(** Combine the numeric and control-flow checks on the same loaded
    check_a execution. No cursor or arithmetic hypothesis is supplied. *)
From ConLeche Require Import AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingSliceBinary AguaLPendingSliceResidue AguaLPendingSliceArithmetic
  AguaLPendingSliceArmSite AguaLPendingSliceParsers AguaLPendingSliceWrites
  AguaLPendingSliceApply AguaLPendingSliceOwners.
Unset Implicit Arguments.
Module AguaLPendingSliceClosed.

Theorem writers input pins : AguaLPendingSliceBinary.Remaining input pins.
Proof.
  exact (AguaLPendingSliceArmSite.remaining input pins AguaLPendingSliceParsers.parsed).
Qed.

Theorem room input pins : AguaLPendingSliceWrites.Room input pins.
Proof. exact (AguaLPendingSliceBinary.room input pins (writers input pins)). Qed.

Theorem remaining input pins m : AguaLPendingSliceOwners.Remaining input pins m.
Proof.
  exact (AguaLPendingSliceApply.remaining input pins m
    (AguaLPendingSliceWrites.targets input pins (room input pins))
    (AguaLPendingSliceResidue.remaining input pins
      (AguaLPendingSliceArithmetic.arithmetic _ _) m)).
Qed.

Theorem ready input pins m n :
  AguaLPendingDriver.Handoff input pins m n -> AguaLPendingScratchPool.Ready m.
Proof.
  intro Hand. exact (AguaLPendingSliceBinary.ready input pins m n Hand
    (writers _ _) (AguaLPendingSliceArithmetic.arithmetic _ _)).
Qed.
End AguaLPendingSliceClosed.
Print Assumptions AguaLPendingSliceClosed.writers AguaLPendingSliceClosed.room
  AguaLPendingSliceClosed.remaining AguaLPendingSliceClosed.ready.
