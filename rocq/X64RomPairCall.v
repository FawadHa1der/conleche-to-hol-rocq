(** Transfer from the return of the first traversal to the second.
    Six scalar instructions on the exhausted path and seven through CALL.
    Every instruction reads its own bytes from the current machine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CheckAPinStart X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomParentSteps X64RomBlockOps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution
  X64RomPairBytes X64RomPairFrame AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CheckAPinStart X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomParentSteps X64RomBlockOps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution
  X64RomPairBytes X64RomPairFrame AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPairCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume.

Lemma prepare_args b d n Q :
  PairImage b (dmem d) -> CursorSlotOwned d -> PairImage b (dmem (saved d)) ->
  resume n Q (State (pairBurn d) (pairPC b 26)) ->
  resume (5+n) Q (State d (afterRomNamesCall b)).
Proof.
  intros Before Own Image Next.
  assert (Start : pairPC b 0 = afterRomNamesCall b) by apply offset_zero.
  rewrite <- Start.
  eapply (pair_step d (op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (pair_step (saved d) (op_4 b) Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U (regs d RAX)).
  split; [exact (slot_value (name_slot_store d 0 (regs d RAX)))|].
  rewrite W_U, writeReg64. cbn [All].
  eapply (pair_step (cursorArg d) (op_8 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (pair_step (countArg d) (op_15 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (pair_step (pairArgs d) (op_22 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma exhausted_steps b d n Q :
  PairImage b (dmem d) -> CursorSlotOwned d -> PairImage b (dmem (saved d)) ->
  U (regs d R14) = 0 -> resume n Q (pairExhausted b d) ->
  resume (6+n) Q (State d (afterRomNamesCall b)).
Proof.
  intros Before Own Image Zero Next.
  eapply (prepare_args b d (1+n) Q Before Own Image).
  eapply (pair_step (pairBurn d) (op_26 b) Image).
  assert (Carry : test CB (status (pairBurn d)) = true).
  { unfold pairBurn. rewrite empty_carry. apply Z.eqb_eq. exact Zero. }
  cbn [interp]. rewrite Carry. exact Next.
Qed.

Lemma call_steps b d n Q :
  PairImage b (dmem d) -> CursorSlotOwned d -> PairImage b (dmem (saved d)) ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem (pairBurn d)) (callSP (pairBurn d)) = Some old) ->
  resume n Q (pairEntered b d) ->
  resume (7+n) Q (State d (afterRomNamesCall b)).
Proof.
  intros Before Own Image Pos CallOwn Next.
  eapply (prepare_args b d (2+n) Q Before Own Image).
  eapply (pair_step (pairBurn d) (op_26 b) Image).
  assert (Carry : test CB (status (pairBurn d)) = false).
  { unfold pairBurn. rewrite empty_carry. apply Z.eqb_neq.
    change (U (regs d R14) <> 0). lia. }
  cbn [interp]. rewrite Carry. cbn [All].
  eapply (pair_step (pairBurn d) (op_32 b) Image).
  cbn [interp]. exact (call_write (resume n Q) (pairBurn d) (afterPair b)
    (romNamesPC b) CallOwn Next).
Qed.

Definition SecondZero b G h d s :=
  s = pairExhausted b d /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) 0 (regs d RAX).
Definition Transfer b G h d ticks s :=
  (ticks = 6%nat /\ SecondZero b G h d s) \/
  (ticks = 7%nat /\ SecondEntry b G h d s).

Theorem transfer b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterRomNamesCall b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    Transfer b G h (machine u) ticks s.
Proof.
  intros Layout Size Apart Low High PC Mem Loaded Space Table bits.
  pose (d := machine u).
  destruct (post_bounds G d Size Space) as [Bounds Room].
  destruct (spill_cursor b G h d Layout Bounds Mem Apart Loaded) as [Own [Memory Code]].
  pose proof (pair_image b _ Low High Loaded) as Before.
  pose proof (pair_image b _ Low High Code) as Image.
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := Transfer b G h d 6).
    assert (Stop : Q (pairExhausted b d)).
    { left. split; [reflexivity|]. split; [reflexivity|]. split; [exact Zero|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Memory|]. split; [exact Code|]. exact (name_slot_store d 0 (regs d RAX)). }
    assert (Run : resume 6 Q u).
    { refine (resume_at_pc 6 Q u _ PC _).
      exact (exhausted_steps b d 0 Q Before Own Image Zero (done Q _ Stop)). }
    exists 6%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := Transfer b G h d 7).
    assert (Enter : Q (pairEntered b d)).
    { right. split; [reflexivity|].
      exact (second_entry b G h d Layout Apart Low High Bounds Room Space Table Pos Memory Code). }
    assert (Run : resume 7 Q u).
    { refine (resume_at_pc 7 Q u _ PC _).
      exact (call_steps b d 0 Q Before Own Image Pos
        (@call_owned G h (pairBurn d) 5 Layout Memory Bounds Room) (done Q _ Enter)). }
    exists 7%nat. exact (runs _ _ _ Run bits).
Qed.

End X64RomPairCall.
Print Assumptions X64RomPairCall.prepare_args X64RomPairCall.exhausted_steps
  X64RomPairCall.call_steps X64RomPairCall.transfer.
