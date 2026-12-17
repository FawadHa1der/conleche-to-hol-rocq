(** Follow the actual argument loads, decrement and unsigned jump.
    For positive R14 push the current return address. For zero R14
    no bytes have changed, and the actual flags include the carry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64RomParentSteps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64ExecutionBound X64NumericExecution X64RomPairFrame
  X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallFrame X64CheckASibling
  X64InstallCountBytes X64InstallFoldBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64RomParentSteps X64NanonResumeNumeric
  X64CodeOverlay X64InternalImage X64ExecutionBound X64NumericExecution X64RomPairFrame
  X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallFrame X64CheckASibling
  X64InstallCountBytes X64InstallFoldBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallFoldCall.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Definition startArg d := setReg d RDI (W 0).
Definition limitArg d := setReg (startArg d) R8 (regs d RAX).
Definition foldArgs d := setReg (limitArg d) R9 (W 0).
Definition primed b u := State (foldArgs (machine u)) (offset (installArgsPC b) 19).
Definition foldBurn d := burned (foldArgs d).
Definition foldBranch b d :=
  if Z.eqb (U (regs d R14)) 0 then exhaustedPC b else offset (installArgsPC b) 29.

Lemma before_burn b G m u :
  CallerAt b G (installArgsPC b) m u ->
  CallerAt b G (offset (installArgsPC b) 19) m (primed b u).
Proof.
  intros [_ Mem Image Space Base Fuel]. constructor.
  - reflexivity.
  - exact Mem.
  - exact Image.
  - exact Space.
  - exact Base.
  - exact Fuel.
Qed.

Lemma fold_carry d : test CB (status (foldBurn d)) = Z.eqb (U (regs d R14)) 0.
Proof. exact (empty_carry (foldArgs d)). Qed.

Lemma fold_branch b d n Q :
  Slice (installArgsPC b) foldOctets (dmem d) -> NameSlot d 3 (regs d RAX) ->
  resume n Q (State (foldBurn d) (foldBranch b d)) ->
  resume (5+n) Q (State d (installArgsPC b)).
Proof.
  intros Image Read Next.
  rewrite <- (offset_zero (installArgsPC b)).
  eapply (reserved_step d (fold_op_0 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (reserved_step (startArg d) (fold_op_7 b) Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U (regs d RAX)).
  split; [exact (@slot_value (startArg d) 3 (regs d RAX) Read)|].
  rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (limitArg d) (fold_op_12 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (reserved_step (foldArgs d) (fold_op_19 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (foldBurn d) (fold_op_23 b) Image).
  cbn [interp]. rewrite fold_carry. unfold foldBranch in Next.
  destruct (Z.eqb (U (regs d R14)) 0); exact Next.
Qed.

Lemma fold_call b d n Q :
  Slice (installArgsPC b) foldOctets (dmem d) -> NameSlot d 3 (regs d RAX) ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem (foldBurn d)) (callSP (foldBurn d)) = Some old) ->
  resume n Q (siblingState (foldPC b) (afterFold b) (foldArgs d)) ->
  resume (6+n) Q (State d (installArgsPC b)).
Proof.
  intros Image Read Pos Push Next.
  eapply (fold_branch b d (1+n) Q Image Read).
  unfold foldBranch. rewrite (proj2 (Z.eqb_neq (U (regs d R14)) 0) ltac:(lia)).
  eapply (reserved_step (foldBurn d) (fold_op_29 b) Image).
  cbn [interp]. exact (call_write (resume n Q) (foldBurn d) (afterFold b)
    (foldPC b) Push Next).
Qed.

Definition FoldZero b G h d s :=
  s = State (foldBurn d) (exhaustedPC b) /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = fuelFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\ dmem (machine s) = dmem d /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  GPost G (frameTop d 7) d (machine s).

Definition FoldEntry b G h d s :=
  SiblingEntry b G h (foldPC b) (afterFold b) (foldArgs d) s.
Definition FoldTransfer b G h d ticks s :=
  (ticks = 5%nat /\ FoldZero b G h d s) \/ (ticks = 6%nat /\ FoldEntry b G h d s).

Lemma fold_zero b G h d :
  U (regs d R14) = 0 -> MemRel G h (dmem d) -> LoadedImage (checkerImage b) (dmem d) ->
  FoldZero b G h d (State (foldBurn d) (exhaustedPC b)).
Proof.
  intros Zero Mem Image.
  assert (Carry : test CB (status (foldBurn d)) = true).
  { rewrite fold_carry, Zero. reflexivity. }
  split; [reflexivity|]. split; [exact Zero|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Carry|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Mem|]. split; [exact Image|].
  constructor; [reflexivity|apply pres_refl].
Qed.

Theorem fold_transfer b G h u :
  Setup b G -> CallerAt b G (installArgsPC b) h u ->
  NameSlot (machine u) 3 (regs (machine u) RAX) ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\ FoldTransfer b G h (machine u) ticks s.
Proof.
  intros [Layout Size _ Apart Low High] [PC Mem Loaded Space Table _] Read bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [_ [Bounds Room]].
  pose proof (fold_slice b _ Low High Loaded) as Image.
  destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
  - pose (Q := FoldTransfer b G h d 5).
    assert (Stop : Q (State (foldBurn d) (exhaustedPC b))).
    { left. split; [reflexivity|]. exact (fold_zero b G h d Zero Mem Loaded). }
    assert (Run : resume 5 Q u).
    { refine (resume_at_pc 5 Q u _ PC _).
      eapply (fold_branch b d 0 Q Image Read).
      unfold foldBranch. rewrite Zero. exact (done Q _ Stop). }
    exists 5%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
    pose (Q := FoldTransfer b G h d 6).
    assert (Enter : Q (siblingState (foldPC b) (afterFold b) (foldArgs d))).
    { right. split; [reflexivity|].
      exact (sibling_entry b G h (foldPC b) (afterFold b) (foldArgs d) Layout Apart
        Bounds Room Space Table Pos Mem Loaded). }
    assert (Run : resume 6 Q u).
    { refine (resume_at_pc 6 Q u _ PC _).
      exact (fold_call b d 0 Q Image Read Pos
        (@call_owned G h (foldBurn d) 5 Layout Mem Bounds Room) (done Q _ Enter)). }
    exists 6%nat. exact (runs _ _ _ Run bits).
Qed.
End X64InstallFoldCall.
