(** From the second traversal's RET, five instructions reach the
    exhausted handler or six enter ca_f_intern_ls. The stack spill takes
    place on both paths. The callee's return word is written only on CALL. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CheckAPinStart X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomParentSteps X64RomBlockOps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution
  X64RomPairBytes X64RomPairFrame X64RomLsBytes X64RomLsFrame
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CheckAPinStart X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomParentSteps X64RomBlockOps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution
  X64RomPairBytes X64RomPairFrame X64RomLsBytes X64RomLsFrame
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomLsCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume.

Lemma ls_prepare b d n Q :
  LsImage b (dmem d) -> CursorSlotOwned d -> LsImage b (dmem (saved d)) ->
  resume n Q (State (lsBurn d) (lsPC b 22)) ->
  resume (4+n) Q (State d (afterPair b)).
Proof.
  intros Before Own Image Next.
  assert (Start : lsPC b 0 = afterPair b) by apply offset_zero.
  rewrite <- Start.
  eapply (ls_step d (ls_op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (ls_step (saved d) (ls_op_4 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (ls_step (lsPointer d) (ls_op_11 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (ls_step (lsArgsSet d) (ls_op_18 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma ls_exhausted_steps b d n Q :
  LsImage b (dmem d) -> CursorSlotOwned d -> LsImage b (dmem (saved d)) ->
  U (regs d R14) = 0 -> resume n Q (lsExhausted b d) ->
  resume (5+n) Q (State d (afterPair b)).
Proof.
  intros Before Own Image Zero Next.
  eapply (ls_prepare b d (1+n) Q Before Own Image).
  eapply (ls_step (lsBurn d) (ls_op_22 b) Image).
  cbn [interp]. rewrite ls_carry, Zero. exact Next.
Qed.

Lemma ls_call_steps b d n Q :
  LsImage b (dmem d) -> CursorSlotOwned d -> LsImage b (dmem (saved d)) ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem (lsBurn d)) (callSP (lsBurn d)) = Some old) ->
  resume n Q (lsEntered b d) ->
  resume (6+n) Q (State d (afterPair b)).
Proof.
  intros Before Own Image Pos CallOwn Next.
  eapply (ls_prepare b d (2+n) Q Before Own Image).
  eapply (ls_step (lsBurn d) (ls_op_22 b) Image).
  assert (Carry : test CB (status (lsBurn d)) = false).
  { rewrite ls_carry. apply Z.eqb_neq. lia. }
  cbn [interp]. rewrite Carry. cbn [All].
  eapply (ls_step (lsBurn d) (ls_op_28 b) Image).
  cbn [interp]. exact (call_write (resume n Q) (lsBurn d) (afterLs b)
    (internLsPC b) CallOwn Next).
Qed.

Definition LsZero b G h d s :=
  s = lsExhausted b d /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = lsFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) 0 (regs d RAX).
Definition LsTransfer b G h d ticks s :=
  (ticks = 5%nat /\ LsZero b G h d s) \/
  (ticks = 6%nat /\ LsEntry b G h d s).

Theorem ls_transfer b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterPair b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    LsTransfer b G h (machine u) ticks s.
Proof.
  intros Layout Size Apart Low High PC Mem Loaded Space Table bits.
  pose (d := machine u).
  destruct (post_bounds G d Size Space) as [Bounds Room].
  destruct (spill_cursor b G h d Layout Bounds Mem Apart Loaded) as [Own [Memory Code]].
  pose proof (ls_image b _ Low High Loaded) as Before.
  pose proof (ls_image b _ Low High Code) as Image.
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := LsTransfer b G h d 5).
    assert (Carry : test CB (status (lsBurn d)) = true).
    { rewrite ls_carry, Zero. reflexivity. }
    assert (Stop : Q (lsExhausted b d)).
    { left. split; [reflexivity|]. split; [reflexivity|]. split; [exact Zero|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Carry|]. split; [reflexivity|].
      split; [exact Memory|]. split; [exact Code|].
      exact (pair_slot d (lsBurn d) 0 (regs d RAX) eq_refl eq_refl
        (name_slot_store d 0 (regs d RAX))). }
    assert (Run : resume 5 Q u).
    { refine (resume_at_pc 5 Q u _ PC _).
      exact (ls_exhausted_steps b d 0 Q Before Own Image Zero (done Q _ Stop)). }
    exists 5%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := LsTransfer b G h d 6).
    assert (Enter : Q (lsEntered b d)).
    { right. split; [reflexivity|].
      exact (ls_entry b G h d Layout Apart Bounds Room Space Table Pos Memory Code). }
    assert (Run : resume 6 Q u).
    { refine (resume_at_pc 6 Q u _ PC _).
      exact (ls_call_steps b d 0 Q Before Own Image Pos
        (@call_owned G h (lsBurn d) 5 Layout Memory Bounds Room) (done Q _ Enter)). }
    exists 6%nat. exact (runs _ _ _ Run bits).
Qed.

End X64RomLsCall.
