(** The first instruction writes slot four. Decode the next five
    in the new memory. Both argument words come from actual loads,
    including the mode preserved in slot zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64RomParentSteps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64ExecutionBound X64NumericExecution X64RomPairFrame
  X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallFrame X64CheckASibling
  X64MemoryFrames X64CheckAPinStart X64InstallFoldBytes X64ParCompactBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64RomParentSteps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64ExecutionBound X64NumericExecution X64RomPairFrame
  X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallFrame X64CheckASibling
  X64MemoryFrames X64CheckAPinStart X64InstallFoldBytes X64ParCompactBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ParCompactCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Definition valueArg d := setReg (slotSaved d 4) RDI (regs d RAX).
Definition compactArgs d := setReg (valueArg d) R8 (W 0).
Definition staged b u := State (compactArgs (machine u)) (offset (afterFold b) 14).
Definition compactBurn d := burned (compactArgs d).
Definition compactBranch b d :=
  if Z.eqb (U (regs d R14)) 0 then exhaustedPC b else offset (afterFold b) 24.

Lemma spill_keeps d i v :
  (i <= 7)%nat -> i <> 4%nat -> NameSlot d i v -> NameSlot (slotSaved d 4) i v.
Proof.
  intros I Diff Read. unfold NameSlot, slotSaved in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) 4 i (regs d RAX))
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma compact_carry d : test CB (status (compactBurn d)) = Z.eqb (U (regs d R14)) 0.
Proof. exact (empty_carry (compactArgs d)). Qed.

Lemma compact_branch b d n Q :
  Slice (afterFold b) compactOctets (dmem d) -> slotOwned d 4 ->
  Slice (afterFold b) compactOctets (dmem (slotSaved d 4)) -> NameSlot d 0 (W 0) ->
  resume n Q (State (compactBurn d) (compactBranch b d)) ->
  resume (5+n) Q (State d (afterFold b)).
Proof.
  intros Before Own Image Mode Next.
  rewrite <- (offset_zero (afterFold b)).
  eapply (reserved_step d (compact_op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d 4) (compact_op_5 b) Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U (regs d RAX)).
  split; [exact (slot_value (name_slot_store d 4 (regs d RAX)))|].
  rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (valueArg d) (compact_op_10 b) Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [exact (@slot_value (valueArg d) 0 (W 0)
    (spill_keeps d 0 (W 0) ltac:(lia) ltac:(lia) Mode))|].
  rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (compactArgs d) (compact_op_14 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (compactBurn d) (compact_op_18 b) Image).
  cbn [interp]. rewrite compact_carry. unfold compactBranch in Next.
  destruct (Z.eqb (U (regs d R14)) 0); exact Next.
Qed.

Lemma compact_call b d n Q :
  Slice (afterFold b) compactOctets (dmem d) -> slotOwned d 4 ->
  Slice (afterFold b) compactOctets (dmem (slotSaved d 4)) -> NameSlot d 0 (W 0) ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem (compactBurn d)) (callSP (compactBurn d)) = Some old) ->
  resume n Q (siblingState (compactPC b) (afterCompact b) (compactArgs d)) ->
  resume (6+n) Q (State d (afterFold b)).
Proof.
  intros Before Own Image Mode Pos Push Next.
  eapply (compact_branch b d (1+n) Q Before Own Image Mode).
  unfold compactBranch. rewrite (proj2 (Z.eqb_neq (U (regs d R14)) 0) ltac:(lia)).
  eapply (reserved_step (compactBurn d) (compact_op_24 b) Image).
  cbn [interp]. exact (call_write (resume n Q) (compactBurn d) (afterCompact b)
    (compactPC b) Push Next).
Qed.

Definition CompactZero b G h d s :=
  s = State (compactBurn d) (exhaustedPC b) /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = fuelFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\ NameSlot (machine s) 4 (regs d RAX) /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  GPost G (frameTop d 7) d (machine s).

Definition CompactEntry b G h u s :=
  CallerAt b G (offset (afterFold b) 14) h (staged b u) /\
  SiblingEntry b G h (compactPC b) (afterCompact b) (compactArgs (machine u)) s.
Definition CompactTransfer b G h u ticks s :=
  (ticks = 5%nat /\ CompactZero b G h (machine u) s) \/
  (ticks = 6%nat /\ CompactEntry b G h u s).

Lemma compact_zero b G h d :
  U (regs d R14) = 0 ->
  MemRel G h (dmem (slotSaved d 4)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 4)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 4)) ->
  CompactZero b G h d (State (compactBurn d) (exhaustedPC b)).
Proof.
  intros Zero Mem Image Keep.
  assert (Carry : test CB (status (compactBurn d)) = true).
  { rewrite compact_carry, Zero. reflexivity. }
  split; [reflexivity|]. split; [exact Zero|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Carry|].
  split; [reflexivity|]. split; [exact (name_slot_store d 4 (regs d RAX))|].
  split; [exact Mem|]. split; [exact Image|]. constructor; [reflexivity|].
  exact (@pres_mono G (frameTop d 5) (frameTop d 7) (dmem d) (dmem (slotSaved d 4))
    Keep ltac:(unfold frameTop; lia)).
Qed.

Theorem compact_transfer b G h u :
  Setup b G -> CallerAt b G (afterFold b) h u -> NameSlot (machine u) 0 (W 0) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\ CompactTransfer b G h u ticks s.
Proof.
  intros [Layout Size _ Apart Low High] [PC Mem Loaded Space Table Fuel] Mode bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [_ [Bounds Room]].
  destruct (spill_result b G h d 4 ltac:(lia) Layout Bounds Mem Apart Loaded)
    as [Own [Memory [Code Keep]]].
  pose proof (compact_slice b _ Low High Loaded) as Before.
  pose proof (compact_slice b _ Low High Code) as Image.
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := CompactTransfer b G h u 5).
    assert (Stop : Q (State (compactBurn d) (exhaustedPC b))).
    { left. split; [reflexivity|]. exact (compact_zero b G h d Zero Memory Code Keep). }
    assert (Run : resume 5 Q u).
    { refine (resume_at_pc 5 Q u _ PC _).
      eapply (compact_branch b d 0 Q Before Own Image Mode).
      unfold compactBranch. rewrite Zero. exact (done Q _ Stop). }
    exists 5%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := CompactTransfer b G h u 6).
    assert (Enter : Q (siblingState (compactPC b) (afterCompact b) (compactArgs d))).
    { right. split; [reflexivity|]. split.
      - constructor; [reflexivity|exact Memory|exact Code|exact Space|exact Table|exact Fuel].
      - exact (sibling_entry b G h (compactPC b) (afterCompact b) (compactArgs d) Layout Apart
          Bounds Room Space Table Pos Memory Code). }
    assert (Run : resume 6 Q u).
    { refine (resume_at_pc 6 Q u _ PC _).
      exact (compact_call b d 0 Q Before Own Image Mode Pos
        (@call_owned G h (compactBurn d) 5 Layout Memory Bounds Room) (done Q _ Enter)). }
    exists 6%nat. exact (runs _ _ _ Run bits).
Qed.
End X64ParCompactCall.
