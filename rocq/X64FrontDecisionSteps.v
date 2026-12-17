(** A fresh load of the spilled RAX word drives JE. Both branches
    execute in the memory left by the spill. No branch consumes a
    guessed flag value. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckAPinStart X64CheckerCallBytes X64RomNamesHead X64RomBlockOps
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution X64RomParentSteps
  X64CodeOverlay X64InternalImage X64RomPairFrame X64ReservedRows X64ReservedSlots
  X64ReservedTrace X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64RomNamesDispatch AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CheckAPinStart
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomParentSteps X64CodeOverlay X64InternalImage
  X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallBytes
  X64FrontCallFrame X64FrontDecisionBytes X64RomNamesDispatch AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontDecisionSteps.
Local Opaque load X64.store resume.

Definition frontPass d := X64Words.eqb (regs d RAX) (W 0).
Definition tested d :=
  let v := regs d RAX in setFlags (slotSaved d 1) (subFlags v (W 0) (sub v (W 0))).
Definition branchPC b d :=
  if frontPass d then decisionPC b 27 else decisionPC b 13.
Definition release56 d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 56) sp (add (W 56) sp))) RSP (add (W 56) sp).
Definition rejected d := namesPop (release56 (setReg (tested d) RAX (W 1))).
Definition counted d := burned (tested d).
Definition fuelPC b d :=
  if Z.eqb (U (regs d R14)) 0 then exhaustedPC b else decisionPC b 37.
Definition preparing b d :=
  State (callState (counted d) (afterPrepare b)) (preparePC b).

Lemma decision_flag d : test CE (status (tested d)) = frontPass d.
Proof.
  change (zf (subFlags (regs d RAX) (W 0) (sub (regs d RAX) (W 0))) = frontPass d).
  exact (sub_zero_equal (regs d RAX) (W 0)).
Qed.

Lemma decision_steps b d n Q :
  Slice (afterFront b) decisionOctets (dmem d) -> slotOwned d 1 ->
  Slice (afterFront b) decisionOctets (dmem (slotSaved d 1)) ->
  resume n Q (State (tested d) (branchPC b d)) ->
  resume (3+n) Q (State d (afterFront b)).
Proof.
  intros Before Own Image Next.
  rewrite <- (offset_zero (afterFront b)).
  eapply (reserved_step d (decision_op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d 1) (decision_op_5 b) Image).
  cbn [interp readRM]. apply readMem_wp. exists (U (regs d RAX)).
  split; [exact (slot_value (name_slot_store d 1 (regs d RAX)))|].
  rewrite W_U. cbn [readOp All].
  eapply (reserved_step (tested d) (decision_op_11 b) Image).
  cbn [interp]. rewrite decision_flag. unfold branchPC in Next.
  destruct (frontPass d); exact Next.
Qed.

Lemma release56_sp d : regs (release56 d) RSP = offset (regs d RSP) 56.
Proof.
  change (add (W 56) (regs d RSP) = offset (regs d RSP) 56).
  unfold X64Words.add. rewrite Z.add_comm. reflexivity.
Qed.

Lemma reject_steps b d ret n Q :
  Slice (afterFront b) decisionOctets (dmem d) -> slotOwned d 1 ->
  Slice (afterFront b) decisionOctets (dmem (slotSaved d 1)) ->
  Slice (returnPC b) returnOctets (dmem (slotSaved d 1)) ->
  frontPass d = false -> NameSlot (slotSaved d 1) 7 ret ->
  resume n Q (State (rejected d) ret) ->
  resume (7+n) Q (State d (afterFront b)).
Proof.
  intros Before Own Image Epilogue Fail Read Next.
  eapply (decision_steps b d (4+n) Q Before Own Image).
  unfold branchPC. rewrite Fail.
  eapply (reserved_step (tested d) (decision_op_13 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (out := setReg (tested d) RAX (W 1)).
  eapply (reserved_step out (decision_op_20 b) Image).
  cbn [interp All]. rewrite <- (offset_zero (returnPC b)).
  eapply (reserved_step out (return_op_0 b) Epilogue).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (release56 out) (return_op_4 b) Epilogue).
  cbn [interp]. apply readMem_wp. exists (U ret).
  split; [rewrite release56_sp; exact Read|].
  rewrite W_U. exact Next.
Qed.

Lemma prepare_flag d :
  test CB (status (counted d)) = Z.eqb (U (regs d R14)) 0.
Proof. exact (empty_carry (tested d)). Qed.

Lemma prepare_guard_steps b d n Q :
  Slice (afterFront b) decisionOctets (dmem d) -> slotOwned d 1 ->
  Slice (afterFront b) decisionOctets (dmem (slotSaved d 1)) ->
  frontPass d = true ->
  resume n Q (State (counted d) (fuelPC b d)) ->
  resume (5+n) Q (State d (afterFront b)).
Proof.
  intros Before Own Image Pass Next.
  eapply (decision_steps b d (2+n) Q Before Own Image).
  unfold branchPC. rewrite Pass.
  eapply (reserved_step (tested d) (decision_op_27 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (counted d) (decision_op_31 b) Image).
  cbn [interp]. rewrite prepare_flag. unfold fuelPC in Next.
  destruct (Z.eqb (U (regs d R14)) 0); exact Next.
Qed.

Lemma prepare_steps b d n Q :
  Slice (afterFront b) decisionOctets (dmem d) -> slotOwned d 1 ->
  Slice (afterFront b) decisionOctets (dmem (slotSaved d 1)) ->
  frontPass d = true -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem (counted d)) (callSP (counted d)) = Some old) ->
  resume n Q (preparing b d) ->
  resume (6+n) Q (State d (afterFront b)).
Proof.
  intros Before Own Image Pass Pos Push Next.
  eapply (prepare_guard_steps b d (1+n) Q Before Own Image Pass).
  unfold fuelPC. rewrite (proj2 (Z.eqb_neq (U (regs d R14)) 0) ltac:(lia)).
  eapply (reserved_step (counted d) (decision_op_37 b) Image).
  assert (NextPC : offset (afterFront b) (37+5) = afterPrepare b) by exact (prepare_return b).
  rewrite NextPC. cbn [interp].
  exact (call_write (resume n Q) (counted d) (afterPrepare b) (preparePC b) Push Next).
Qed.

End X64FrontDecisionSteps.
