(** Seven executed instructions following the par_compact RET.
    The result is addition modulo 2^64, with no range hypothesis on
    the loaded control word. This speaks only about the return from
    check_a, not the later acceptance test in its caller. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CompilerBin
  X64CheckAPinStart X64CheckerCallBytes X64RomNamesHead X64RomNamesDispatch X64RomBlockOps
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution X64RomParentSteps
  X64CodeOverlay X64InternalImage X64RomPairFrame X64ReservedRows X64ReservedSlots
  X64ReservedTrace X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps
  X64FrontDecisionFrame X64ParCompactBytes X64CheckAResultBytes X64CheckAResultRead
  AguaL AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CompilerBin
  X64CheckAPinStart X64CheckerCallBytes X64RomNamesHead X64RomNamesDispatch X64RomBlockOps
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution X64RomParentSteps
  X64CodeOverlay X64InternalImage X64RomPairFrame X64ReservedRows X64ReservedSlots
  X64ReservedTrace X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps
  X64FrontDecisionFrame X64ParCompactBytes X64CheckAResultBytes X64CheckAResultRead
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAResultSteps.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Definition mark d := setReg (slotSaved d 2) RAX (W (-9223372036854775808)).
Definition sampled d x := setReg (mark d) RCX x.
Definition combined d x := addAcc (sampled d x) x.
Definition returned d x := namesPop (release56 (combined d x)).

Lemma result_steps b d x n Q :
  Slice (afterCompact b) resultOctets (dmem d) -> slotOwned d 2 ->
  Slice (afterCompact b) resultOctets (dmem (slotSaved d 2)) ->
  Slice (returnPC b) returnOctets (dmem (slotSaved d 2)) ->
  load 8 (dmem (mark d)) (addr (mark d) (slot R15 44112)) = Some (U x) ->
  NameSlot (slotSaved d 2) 7 (afterCall b) ->
  resume n Q (State (returned d x) (afterCall b)) ->
  resume (7+n) Q (State d (afterCompact b)).
Proof.
  intros Before Own Image Epilogue Read Ret Next.
  rewrite <- (offset_zero (afterCompact b)).
  eapply (reserved_step d (result_op_0 b) Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d 2) (result_op_5 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (reserved_step (mark d) (result_op_15 b) Image).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U x).
  split; [exact Read|]. rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (sampled d x) (result_op_22 b) Image).
  cbn [interp readOp]. rewrite readReg64, readReg64, writeReg64. cbn [All].
  eapply (reserved_step (combined d x) (result_op_25 b) Image).
  cbn [interp All]. rewrite <- (offset_zero (returnPC b)).
  eapply (reserved_step (combined d x) (return_op_0 b) Epilogue).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (release56 (combined d x)) (return_op_4 b) Epilogue).
  cbn [interp]. apply readMem_wp. exists (U (afterCall b)).
  split; [rewrite release56_sp; exact Ret|].
  rewrite W_U. exact Next.
Qed.

Record Accepted b G h d s x : Prop := {
  ac_state : s = State (returned d x) (afterCall b);
  ac_pc : pc s = afterCall b;
  ac_read : load 8 (dmem (mark d)) (addr (mark d) (slot R15 44112)) = Some (U x);
  ac_load : AguaL.ld64 h (AguaL.tier0 1) (W 130) = AguaL.Ok x;
  ac_rax : regs (machine s) RAX = add (W 9223372036854775808) x;
  ac_memory : MemRel G h (dmem (machine s));
  ac_image : LoadedImage (checkerImage b) (dmem (machine s));
  ac_space : Distance G (machine s) = 1073741824;
  ac_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ac_fuel : regs (machine s) R14 = regs d R14;
  ac_post : TPost G 7 d (machine s)
}.

Lemma result_frame b G h d x :
  LayoutOk G -> FrameBounds G d 7 -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  MemRel G h (dmem (slotSaved d 2)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 2)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 2)) ->
  AguaL.ld64 h (AguaL.tier0 1) (W 130) = AguaL.Ok x ->
  load 8 (dmem (mark d)) (addr (mark d) (slot R15 44112)) = Some (U x) ->
  Accepted b G h d (State (returned d x) (afterCall b)) x.
Proof.
  intros Layout Bounds Space Table Memory Image Keep Source Physical.
  assert (SP : U (regs (returned d x) RSP) = U (regs d RSP) + 64).
  { exact (rejected_unsigned G d Layout Bounds). }
  constructor.
  - reflexivity.
  - reflexivity.
  - exact Physical.
  - exact Source.
  - change (add x (W (-9223372036854775808)) = add (W 9223372036854775808) x).
    assert (Same : W (-9223372036854775808) = W 9223372036854775808).
    { apply U_injective. rewrite !U_W. reflexivity. }
    rewrite Same, X64CompilerBin.add_comm. reflexivity.
  - exact Memory.
  - exact Image.
  - cbn [machine]. unfold Distance in Space |- *. rewrite SP. lia.
  - exact Table.
  - reflexivity.
  - cbn [machine]. constructor.
    + rewrite SP. unfold frameTop. pose proof (U_range (regs d RSP)). lia.
    + reflexivity.
    + reflexivity.
    + exact (Z.le_refl (U (regs d R14))).
    + exact (@pres_mono G (frameTop d 5) (frameTop d 7) (dmem d) (dmem (slotSaved d 2))
        Keep ltac:(unfold frameTop; lia)).
Qed.

Theorem result_transfer b G h u :
  Setup b G -> CallerAt b G (afterCompact b) h u -> NameSlot (machine u) 7 (afterCall b) ->
  forall bits, exists x s rest,
    drive numericExecute 7 u bits = Some (s,rest) /\ Accepted b G h (machine u) s x.
Proof.
  intros [Layout Size Tab Apart Low High] [PC Mem Loaded Space Table _] Ret bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [Full [Bounds _]].
  destruct (spill_result b G h d 2 ltac:(lia) Layout Bounds Mem Apart Loaded)
    as [Own [Memory [Code Keep]]].
  pose proof (result_slice b _ Low High Loaded) as Before.
  pose proof (result_slice b _ Low High Code) as Image.
  pose proof (return_slice b _ Low High Code) as Epilogue.
  destruct (result_read G h (mark d) Layout Tab Memory Table) as (x & Source & Read).
  pose (Q := fun s => Accepted b G h d s x).
  assert (Post : Q (State (returned d x) (afterCall b))).
  { exact (result_frame b G h d x Layout Full Space Table Memory Code Keep Source Read). }
  assert (Run : resume 7 Q u).
  { refine (resume_at_pc 7 Q u _ PC _).
    exact (result_steps b d x 0 Q Before Own Image Epilogue Read
      (X64FrontCallFrame.other_local d 7 _ ltac:(lia) ltac:(lia) Ret) (done Q _ Post)). }
  exists x. exact (runs _ _ _ Run bits).
Qed.
End X64CheckAResultSteps.
