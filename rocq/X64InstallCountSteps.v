(** A spill at slot 2 precedes the guard. All five following fetches
    see its effect. Only the positive-length path loads element zero
    and writes the captured count to slot 3. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinBytes X64CheckAPinStart X64CheckerCallBytes X64PresizeReads
  X64RomNamesHead X64RomBlockOps X64NanonResumeNumeric X64ReservedRows X64ReservedSlots
  X64FrontCallBytes X64InstallCountBytes X64InstallCountRead AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinBytes X64CheckAPinStart X64CheckerCallBytes X64PresizeReads
  X64RomNamesHead X64RomBlockOps X64NanonResumeNumeric X64ReservedRows X64ReservedSlots
  X64FrontCallBytes X64InstallCountBytes X64InstallCountRead AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallCountSteps.
Local Opaque load X64.store resume.

Definition compared d m :=
  let len := countLen m in setFlags (slotSaved d 2) (subFlags len (W 0) (sub len (W 0))).
Definition countNext b m :=
  if U (countLen m) <=? 0 then pinErrorPC b else offset (countJumpPC b) 6.
Definition withBase G d m := setReg (compared d m) RAX (headerBase G 67).
Definition sampled G d m := setReg (withBase G d m) RAX (firstWord m).
Definition captured G d m := slotSaved (sampled G d m) 3.

Lemma count_flag d m : test CBE (status (compared d m)) = (U (countLen m) <=? 0).
Proof. exact (unsigned_be (countLen m) (W 0)). Qed.

Lemma count_guard_steps b G d m n Q :
  Slice (afterAllPins b) compareOctets (dmem d) -> slotOwned d 2 ->
  Slice (afterAllPins b) compareOctets (dmem (slotSaved d 2)) ->
  Slice (countJumpPC b) countOctets (dmem (slotSaved d 2)) ->
  CountMetadata G m (slotSaved d 2) ->
  resume n Q (State (compared d m) (countNext b m)) ->
  resume (3+n) Q (State d (afterAllPins b)).
Proof.
  intros Before Own Compare Count Meta Next.
  rewrite <- (offset_zero (afterAllPins b)).
  eapply (reserved_step d (compare_op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d 2) (compare_op_5 b) Compare).
  cbn [interp readRM]. apply readMem_wp. exists (U (countLen m)).
  split; [exact (cm_length _ _ _ Meta)|].
  rewrite W_U. cbn [readOp All].
  assert (Branch : offset (afterAllPins b) (5+8) = countJumpPC b) by exact (count_jump b).
  rewrite Branch, <- (offset_zero (countJumpPC b)).
  eapply (reserved_step (compared d m) (count_op_0 b) Count).
  cbn [interp]. rewrite count_flag. unfold countNext in Next.
  destruct (U (countLen m) <=? 0); exact Next.
Qed.

Lemma count_address G d m :
  addr (withBase G d m) (slot RAX 0) = headerBase G 67.
Proof.
  change (W (U (headerBase G 67) + 0 + 0) = headerBase G 67).
  rewrite !Z.add_0_r, W_U. reflexivity.
Qed.

Lemma count_success_steps b G d m n Q :
  Slice (afterAllPins b) compareOctets (dmem d) -> slotOwned d 2 ->
  Slice (afterAllPins b) compareOctets (dmem (slotSaved d 2)) ->
  Slice (countJumpPC b) countOctets (dmem (slotSaved d 2)) ->
  CountMetadata G m (slotSaved d 2) -> 0 < U (countLen m) ->
  slotOwned (sampled G d m) 3 ->
  resume n Q (State (captured G d m) (installArgsPC b)) ->
  resume (6+n) Q (State d (afterAllPins b)).
Proof.
  intros Before Own Compare Count Meta Pos Space Next.
  eapply (count_guard_steps b G d m (3+n) Q Before Own Compare Count Meta).
  unfold countNext. rewrite (proj2 (Z.leb_gt _ _) Pos).
  eapply (reserved_step (compared d m) (count_op_6 b) Count).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 67)).
  split; [exact (cm_base _ _ _ Meta)|]. rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (withBase G d m) (count_op_13 b) Count).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (firstWord m)).
  split; [rewrite count_address; exact (proj2 (cm_full _ _ _ Meta Pos))|].
  rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (sampled G d m) (count_op_16 b) Count).
  assert (Args : offset (countJumpPC b) (16+5) = installArgsPC b) by exact (install_args b).
  rewrite Args.
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. exact (conj Space Next).
Qed.
End X64InstallCountSteps.
