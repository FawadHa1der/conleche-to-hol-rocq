(** The three-instruction resource exit and four-instruction call path
    perform the same local spill. Fetch again from the modified memory
    before the counter test and CALL. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckAPinStart X64CheckerCallBytes X64RomNamesHead X64RomBlockOps
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution X64RomParentSteps
  X64CodeOverlay X64InternalImage X64RomPairFrame X64ReservedRows X64ReservedSlots
  X64ReservedTrace X64FrontCallBytes X64FrontCallFrame AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CheckAPinStart
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomParentSteps X64CodeOverlay X64InternalImage
  X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallBytes
  X64FrontCallFrame AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Definition nextBranch b p d :=
  if Z.eqb (U (regs d R14)) 0 then exhaustedPC b else offset p 15.

Lemma three_steps b p xs dest d n Q :
  NullaryRows b p xs dest -> Slice p xs (dmem d) -> slotOwned d 2 ->
  Slice p xs (dmem (slotSaved d 2)) ->
  resume n Q (State (checked d) (nextBranch b p d)) ->
  resume (3+n) Q (State d p).
Proof.
  intros [Save Subtract Branch _] Before Own Image Next.
  rewrite <- (offset_zero p). eapply (reserved_step d Save Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d 2) Subtract Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (checked d) Branch Image).
  cbn [interp]. rewrite counter_test. unfold nextBranch in Next.
  destruct (Z.eqb (U (regs d R14)) 0); exact Next.
Qed.

Lemma four_steps b p xs dest d n Q :
  NullaryRows b p xs dest -> Slice p xs (dmem d) -> slotOwned d 2 ->
  Slice p xs (dmem (slotSaved d 2)) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem (checked d)) (callSP (checked d)) = Some old) ->
  resume n Q (called dest (offset p 20) d) ->
  resume (4+n) Q (State d p).
Proof.
  intros Rows Before Own Image Pos Push Next.
  eapply (three_steps b p xs dest d (1+n) Q Rows Before Own Image).
  unfold nextBranch. rewrite (proj2 (Z.eqb_neq (U (regs d R14)) 0) ltac:(lia)).
  eapply (reserved_step (checked d) (nr_call _ _ _ _ Rows) Image).
  cbn [interp]. exact (call_write (resume n Q) (checked d) (offset p 20) dest Push Next).
Qed.

Definition NullaryZero b G h d s :=
  s = State (checked d) (exhaustedPC b) /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = fuelFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) 2 (regs d RAX) /\ GPost G (frameTop d 7) d (machine s).

Definition NullaryTransfer b G h dest ret d ticks s :=
  (ticks = 3%nat /\ NullaryZero b G h d s) \/
  (ticks = 4%nat /\ NullaryEntry b G h dest ret d s).

Lemma counter_zero b G h d :
  U (regs d R14) = 0 ->
  MemRel G h (dmem (slotSaved d 2)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 2)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 2)) ->
  NullaryZero b G h d (State (checked d) (exhaustedPC b)).
Proof.
  intros Zero Memory Image Keep.
  assert (Carry : test CB (status (checked d)) = true).
  { rewrite counter_test, Zero. reflexivity. }
  split; [reflexivity|]. split; [exact Zero|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Carry|].
  split; [reflexivity|]. split; [exact Memory|]. split; [exact Image|].
  split; [exact (saved_slot d 2 (checked d) 2 _ eq_refl eq_refl (name_slot_store d 2 (regs d RAX)))|].
  constructor; [reflexivity|].
  eapply pres_mono; [exact Keep|unfold frameTop; lia].
Qed.

Theorem nullary_transfer b G p xs dest h u :
  LinkedSlice b p xs -> NullaryRows b p xs dest ->
  Setup b G -> CallerAt b G p h u ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    NullaryTransfer b G h dest (offset p 20) (machine u) ticks s.
Proof.
  intros Linked Rows [Layout Size _ Apart Low High] [PC Mem Loaded Space Table _] bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [_ [Bounds Room]].
  destruct (spill_result b G h d 2 ltac:(lia) Layout Bounds Mem Apart Loaded)
    as [Own [Memory [Code Keep]]].
  pose proof (Linked _ Low High Loaded) as Before.
  pose proof (Linked _ Low High Code) as Image.
  pose (P := NullaryTransfer b G h dest (offset p 20) d).
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := P 3%nat).
    assert (Stop : Q (State (checked d) (exhaustedPC b))).
    { left. split; [reflexivity|]. exact (counter_zero b G h d Zero Memory Code Keep). }
    assert (Run : resume 3 Q u).
    { refine (resume_at_pc 3 Q u _ PC _).
      eapply (three_steps b p xs dest d 0 Q Rows Before Own Image).
      unfold nextBranch. rewrite Zero. exact (done Q _ Stop). }
    exists 3%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := P 4%nat).
    assert (Enter : Q (called dest (offset p 20) d)).
    { right. split; [reflexivity|].
      exact (nullary_entry b G h dest (offset p 20) d Layout Apart Bounds Room Space
        Table Pos Memory Code). }
    assert (Run : resume 4 Q u).
    { refine (resume_at_pc 4 Q u _ PC _).
      exact (four_steps b p xs dest d 0 Q Rows Before Own Image Pos
        (@call_owned G h (checked d) 5 Layout Memory Bounds Room) (done Q _ Enter)). }
    exists 4%nat. exact (runs _ _ _ Run bits).
Qed.
End X64FrontCall.
