(** Dispatch on handle width first, then on R14. A failed width check
    transfers to ca_error without decrementing the counter. A zero
    counter after a fitting handle transfers to ca_exhausted. Neither
    stop implies that the corresponding callee has run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64CheckerCallBytes
  X64CheckAPinBytes X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedEntry
  X64ReservedSteps AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Memory X64CallHoare X64CheckerCallBytes
  X64CheckAPinBytes X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedEntry
  X64ReservedSteps AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume.

Definition GuardRejected b G h j d s :=
  s = State (capChecked d j) (pinErrorPC b) /\ 4294967296 <= U (regs d RAX) /\
  pc s = pinErrorPC b /\ regs (machine s) R14 = regs d R14 /\
  status (machine s) = capFlags d /\ test CBE (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) j (regs d RAX) /\ GPost G (frameTop d 5) d (machine s).

Definition GuardExhausted b G h j reload d s :=
  s = State (fuelChecked d j reload) (exhaustedPC b) /\
  U (regs d RAX) < 4294967296 /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = fuelFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) j (regs d RAX) /\ GPost G (frameTop d 5) d (machine s).

Definition ReservedTransfer b G h j reload dest ret d ticks s :=
  (ticks = 4%nat /\ GuardRejected b G h j d s) \/
  (ticks = burnedSteps reload /\ GuardExhausted b G h j reload d s) \/
  (ticks = Datatypes.S (burnedSteps reload) /\ ReservedEntry b G h j reload dest ret d s).

Lemma rejected b G h d j :
  4294967296 <= U (regs d RAX) ->
  MemRel G h (dmem (slotSaved d j)) -> LoadedImage (checkerImage b) (dmem (slotSaved d j)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d j)) ->
  GuardRejected b G h j d (State (capChecked d j) (pinErrorPC b)).
Proof.
  intros Large Memory Code Keep.
  assert (Flag : test CBE (status (capChecked d j)) = true).
  { rewrite guard_flag. apply Z.leb_le. exact Large. }
  split; [reflexivity|]. split; [exact Large|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Flag|].
  split; [reflexivity|]. split; [exact Memory|]. split; [exact Code|].
  split; [exact (current_slot d j)|]. constructor; [reflexivity|exact Keep].
Qed.

Lemma exhausted b G h d j reload :
  U (regs d RAX) < 4294967296 -> U (regs d R14) = 0 ->
  MemRel G h (dmem (slotSaved d j)) -> LoadedImage (checkerImage b) (dmem (slotSaved d j)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d j)) ->
  GuardExhausted b G h j reload d (State (fuelChecked d j reload) (exhaustedPC b)).
Proof.
  intros Valid Zero Memory Code Keep.
  assert (Flag : test CB (status (fuelChecked d j reload)) = true).
  { rewrite fuel_flag, Zero. reflexivity. }
  assert (Slot : NameSlot (fuelChecked d j reload) j (regs d RAX)).
  { refine (saved_slot d j (fuelChecked d j reload) j (regs d RAX) _ _
      (name_slot_store d j (regs d RAX))); destruct reload; reflexivity. }
  split; [reflexivity|]. split; [exact Valid|]. split; [exact Zero|].
  split; [reflexivity|]. split; [destruct reload; reflexivity|].
  split; [destruct reload; reflexivity|]. split; [exact Flag|].
  split; [destruct reload; reflexivity|]. split; [destruct reload; exact Memory|].
  split; [destruct reload; exact Code|]. split; [exact Slot|].
  constructor.
  - destruct reload; reflexivity.
  - destruct reload; exact Keep.
Qed.

Theorem reserved_transfer b p xs j reload dest G h u :
  (j < 5)%nat -> LinkedSlice b p xs -> CallRows b p xs j reload dest ->
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = p -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    ReservedTransfer b G h j reload dest (nextPC p reload) (machine u) ticks s.
Proof.
  intros J Linked Rows Layout Size Apart Low High PC Mem Loaded Space Table bits.
  pose (d := machine u).
  destruct (post_bounds G d Size Space) as [Bounds Room].
  destruct (spill_result b G h d j J Layout Bounds Mem Apart Loaded)
    as [Own [Memory [Code Keep]]].
  pose proof (Linked _ Low High Loaded) as Before.
  pose proof (Linked _ Low High Code) as Image.
  pose (P := ReservedTransfer b G h j reload dest (nextPC p reload) d).
  destruct (Z_lt_ge_dec (U (regs d RAX)) 4294967296) as [Valid|Wide].
  2: { assert (Large : 4294967296 <= U (regs d RAX)) by lia.
       pose (Q := P 4%nat).
       assert (Stop : Q (State (capChecked d j) (pinErrorPC b))).
       { left. split; [reflexivity|]. exact (rejected b G h d j Large Memory Code Keep). }
       assert (Run : resume 4 Q u).
       { refine (resume_at_pc 4 Q u _ PC _).
         eapply (guard_steps b p xs j d 0 Q (call_guard _ _ _ _ _ _ Rows) Before Own Image).
         unfold guardNext. rewrite (proj2 (Z.leb_le _ _) Large). exact (done Q _ Stop). }
       exists 4%nat. exact (runs _ _ _ Run bits). }
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := P (burnedSteps reload)).
    assert (Stop : Q (State (fuelChecked d j reload) (exhaustedPC b))).
    { right. left. split; [reflexivity|].
      exact (exhausted b G h d j reload Valid Zero Memory Code Keep). }
    assert (Run : resume (burnedSteps reload) Q u).
    { refine (resume_at_pc _ Q u _ PC _).
      rewrite <- (Nat.add_0_r (burnedSteps reload)).
      eapply (checked_steps b p xs j reload dest d 0 Q Rows Before Own Image Valid).
      unfold burnNext. rewrite Zero. exact (done Q _ Stop). }
    exists (burnedSteps reload). exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := P (Datatypes.S (burnedSteps reload))).
    assert (Enter : Q (entered j reload dest (nextPC p reload) d)).
    { right. right. split; [reflexivity|].
      exact (reserved_entry b G h j reload dest (nextPC p reload) d J Layout Apart
        Bounds Room Space Table Valid Pos Memory Code). }
    assert (OwnCall : exists old, load 8 (dmem (fuelChecked d j reload))
      (callSP (fuelChecked d j reload)) = Some old).
    { refine (@call_owned G h (fuelChecked d j reload) 5 Layout _ _ _).
      - destruct reload; exact Memory.
      - destruct reload; exact Bounds.
      - destruct reload; exact Room. }
    assert (Run : resume (Datatypes.S (burnedSteps reload)) Q u).
    { refine (resume_at_pc _ Q u _ PC _).
      rewrite <- (Nat.add_0_r (Datatypes.S (burnedSteps reload))).
      exact (entered_steps b p xs j reload dest d 0 Q Rows Before Own Image Valid Pos
        OwnCall (done Q _ Enter)). }
    exists (Datatypes.S (burnedSteps reload)). exact (runs _ _ _ Run bits).
Qed.

End X64ReservedCall.
