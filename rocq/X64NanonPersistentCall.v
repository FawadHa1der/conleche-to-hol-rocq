(** The reached first miss stores all four outputs and checks CTL[1].
    With scratch closed the interner calls the persistent push. The
    frame is carried across every write and every instruction is read
    through [numericExecute] at the then-current memory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64MemoryOwnership X64CompilerBin X64CallHoare
  X64SetupStoreBytes X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame
  X64PresizeGroups X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush X64PresizeReads X64InternNanonHead X64NanonFindHead
  X64NanonResumeNumeric AguaLTable AguaLTableFacts AguaLCheckLoadedPresize
  AguaLCheckLoadedNanon AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64MemoryOwnership X64CompilerBin X64CallHoare
  X64SetupStoreBytes X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame
  X64PresizeGroups X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush X64PresizeReads X64InternNanonHead X64NanonFindHead
  X64NanonResumeNumeric AguaLTable AguaLTableFacts AguaLCheckLoadedPresize
  AguaLCheckLoadedNanon.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPersistentCall.
Local Opaque checkerTable presized load.

Lemma scratch_flag input pins : ZeroCell (presized input pins) 1 1.
Proof.
  apply probe_checked; [unfold wordModulus; lia|exact (scratch_closed input pins)].
Qed.

Lemma scratch_read G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> ZeroCell m 1 1 ->
  load 8 (dmem d) (addr d (slot R15 43080)) = Some (U (W 0)).
Proof.
  intros Layout Table M Base Cells. destruct control_slot as [Dom Off].
  rewrite <- Table in Dom, Off.
  assert (At : addr d (slot R15 43080) = offset (headerBase G 1) (8*1)).
  { change (descriptor d 43080 = offset (headerBase G 1) (8*1)).
    rewrite (@descriptor_table_cell G d 43080 Base).
    unfold headerBase. rewrite address_offset, (@layout_relative G Layout _ _ Dom Off).
    unfold tableCell, address. rewrite !Nat2Z.inj_add, Z2Nat.id by lia.
    f_equal. lia. }
  rewrite At. exact (probe_read G m d 1 1 M Dom Cells).
Qed.

Lemma sp32 d : addr d (slot RSP 32) = offset (regs d RSP) 32.
Proof. exact (pin_sp_address d 32). Qed.

Lemma locals_store b G m ret origin d i v :
  LayoutOk G -> InternNanonOffStack b G -> NanonLocals b G m ret origin d ->
  (0 < i < 6)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some old) /\
  NanonLocals b G m ret origin (pinWrite d (8*i) v).
Proof.
  intros Layout Apart [Frame Hash Return] Range.
  destruct (nanon_frame_store b G m origin d (8*i) v Layout Apart Frame ltac:(lia))
    as [Owned Stored].
  split; [exact Owned|]. constructor.
  - exact Stored.
  - exact (reader_slot_other d i 0 v nanonHash ltac:(lia) ltac:(lia) ltac:(lia) Hash).
  - exact (reader_slot_other d i 6 v ret ltac:(lia) ltac:(lia) ltac:(lia) Return).
Qed.

Lemma locals_same b G m ret origin d t :
  NanonLocals b G m ret origin d -> Unchanged d t ->
  NanonLocals b G m ret origin t.
Proof.
  intros [Frame Hash Return] Same. constructor.
  - exact (nanon_unchanged b G m origin d t Frame Same).
  - exact (reader_slot_unchanged d t 0 nanonHash Same Hash).
  - exact (reader_slot_unchanged d t 6 ret Same Return).
Qed.

Lemma spill b G m ret origin d n Q :
  LayoutOk G -> InternNanonOffStack b G -> NanonLocals b G m ret origin d ->
  regs d RAX = W 0 -> regs d RDI = W 0 -> regs d R8 = W 7 -> regs d R9 = W 0 ->
  (forall t, NanonLocals b G m ret origin t -> regs t R14 = regs d R14 ->
    NameSlot t 2 (W 0) -> NameSlot t 4 (W 7) ->
    resume n Q (State t (internNanonOffset b 83))) ->
  resume (4+n) Q (State d (afterNanonFind b)).
Proof.
  intros Layout Apart L0 Hit Index Home Gen Next.
  destruct (locals_store b G m ret origin d 2 (W 0) Layout Apart L0 ltac:(lia))
    as [Owned0 L1].
  eapply (resume_step b _ _ d _ _ _ (intern_nanon_op_63 b) (decoded_63 b));
    [exact (nn_image _ _ _ _ _ (nl_frame _ _ _ _ _ _ L0))|].
  cbn [interp readOp]. rewrite readReg64, Hit. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact Owned0|].
  pose (x := pinWrite d 16 (W 0)).
  assert (Hit1 : NameSlot x 2 (W 0)) by exact (name_slot_store d 2 (W 0)).
  destruct (locals_store b G m ret origin x 3 (W 0) Layout Apart L1 ltac:(lia))
    as [Owned1 L2].
  eapply (resume_step b _ _ x _ _ _ (intern_nanon_op_68 b) (decoded_68 b));
    [exact (nn_image _ _ _ _ _ (nl_frame _ _ _ _ _ _ L1))|].
  assert (Index1 : regs x RDI = W 0) by exact Index.
  cbn [interp readOp]. rewrite readReg64, Index1. cbn [writeRM]. rewrite name_sp24.
  apply writeMem_wp. split; [exact Owned1|].
  pose (y := pinWrite x 24 (W 0)).
  assert (Hit2 : NameSlot y 2 (W 0)).
  { exact (reader_slot_other x 3 2 (W 0) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) Hit1). }
  destruct (locals_store b G m ret origin y 4 (W 7) Layout Apart L2 ltac:(lia))
    as [Owned2 L3].
  eapply (resume_step b _ _ y _ _ _ (intern_nanon_op_73 b) (decoded_73 b));
    [exact (nn_image _ _ _ _ _ (nl_frame _ _ _ _ _ _ L2))|].
  assert (Home2 : regs y R8 = W 7) by exact Home.
  cbn [interp readOp]. rewrite readReg64, Home2. cbn [writeRM]. rewrite sp32.
  apply writeMem_wp. split; [exact Owned2|].
  pose (z := pinWrite y 32 (W 7)).
  assert (Hit3 : NameSlot z 2 (W 0)).
  { exact (reader_slot_other y 4 2 (W 7) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) Hit2). }
  assert (Home3 : NameSlot z 4 (W 7)) by exact (name_slot_store y 4 (W 7)).
  destruct (locals_store b G m ret origin z 5 (W 0) Layout Apart L3 ltac:(lia))
    as [Owned3 L4].
  eapply (resume_step b _ _ z _ _ _ (intern_nanon_op_78 b) (decoded_78 b));
    [exact (nn_image _ _ _ _ _ (nl_frame _ _ _ _ _ _ L3))|].
  assert (Gen3 : regs z R9 = W 0) by exact Gen.
  cbn [interp readOp]. rewrite readReg64, Gen3. cbn [writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact Owned3|].
  apply (Next (pinWrite z 40 (W 0))); [exact L4|reflexivity| |].
  - exact (reader_slot_other z 5 2 (W 0) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) Hit3).
  - exact (reader_slot_other z 5 4 (W 0) (W 7) ltac:(lia) ltac:(lia) ltac:(lia) Home3).
Qed.

Lemma persistent b G m ret origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> ZeroCell m 1 1 ->
  NanonLocals b G m ret origin d -> NameSlot d 2 (W 0) -> NameSlot d 4 (W 7) ->
  (forall t, NanonLocals b G m ret origin t -> regs t R14 = regs d R14 ->
    NameSlot t 4 (W 7) -> resume n Q (State t (internNanonOffset b 247))) ->
  resume (5+n) Q (State d (internNanonOffset b 83)).
Proof.
  intros Layout Table Flag Locals Hit Home Next.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nn_image _ _ _ _ _ Frame) as Image.
  eapply (resume_step b _ _ d _ _ _ (intern_nanon_op_83 b) (decoded_83 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [rewrite pin_sp16; exact Hit|]. rewrite W_U. cbn [readOp All].
  pose (x := setFlags d (subFlags (W 0) (W 0) (sub (W 0) (W 0)))).
  eapply (resume_step b _ _ x _ _ _ (intern_nanon_op_89 b) (decoded_89 b)); [exact Image|].
  cbn [interp]. change (test CE (status x)) with true. cbn [All].
  eapply (resume_step b _ _ x _ _ _ (intern_nanon_op_110 b) (decoded_110 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [exact (scratch_read G m x Layout Table (nn_memory _ _ _ _ _ Frame)
    (nn_table _ _ _ _ _ Frame) Flag)|].
  rewrite W_U, writeReg64. cbn [All].
  pose (y := setReg x RAX (W 0)).
  eapply (resume_step b _ _ y _ _ _ (intern_nanon_op_117 b) (decoded_117 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (z := setFlags y (subFlags (W 0) (W 0) (sub (W 0) (W 0)))).
  eapply (resume_step b _ _ z _ _ _ (intern_nanon_op_121 b) (decoded_121 b)); [exact Image|].
  cbn [interp]. change (test CE (status z)) with true. cbn [All].
  assert (Stable : Unchanged d z) by (constructor; reflexivity).
  exact (Next z (locals_same b G m ret origin d z Locals Stable) eq_refl
    (reader_slot_unchanged d z 4 (W 7) Stable Home)).
Qed.

Record AtNanonPush b G m ret origin s : Prop := {
  push_pc : pc s = nanonPushPC b;
  push_memory : MemRel G m (dmem (machine s));
  push_bounds : FrameBounds G (machine s) 0;
  push_sp : regs (machine s) RSP = sub (sub (regs origin RSP) (W 48)) (W 8);
  push_distance : U (regs (machine s) RSP) = U (regs origin RSP) - 56;
  push_space : Z.of_nat (stackLow G) + 216 <= U (regs (machine s) RSP);
  push_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  push_fuel : U (regs (machine s) R14) = 4611686018427366516;
  push_tier : regs (machine s) RDI = W 0;
  push_index : regs (machine s) R8 = W 7;
  push_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (internNanonOffset b 274));
  push_saved_hash : NameSlot (machine s) 1 nanonHash;
  push_saved_return : NameSlot (machine s) 7 ret;
  push_vec : zmms (machine s) = zmms origin;
  push_keep : NamesKept G origin (machine s);
  push_image : InternNanonImage b (dmem (machine s));
  push_before : exists d, NanonLocals b G m ret origin d /\
    machine s = callState (burned d) (internNanonOffset b 274)
}.

Lemma nanon_push_post b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> U (regs d R14) = 4611686018427366517 ->
  regs d RDI = W 0 -> regs d R8 = W 7 ->
  AtNanonPush b G m ret origin
    (State (callState (burned d) (internNanonOffset b 274)) (nanonPushPC b)).
Proof.
  intros Layout Apart Locals Fuel Tier Arg.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nanon_call_keeps b G m origin d (internNanonOffset b 274) Frame) as Kept.
  destruct Frame as [Memory Bounds Room Space SP Table Vec Keep Image].
  destruct (@physical_call_push G m (burned d) 6 (internNanonOffset b 274) Layout Memory Bounds Room)
    as [Pushed Stack].
  assert (Distance : U (regs (callState (burned d) (internNanonOffset b 274)) RSP) =
    U (regs origin RSP) - 56).
  { rewrite call_stack. change (U (callSP d) = U (regs origin RSP) - 56).
    rewrite (@call_sp_unsigned G d Room), SP, subtract_small by lia. lia. }
  constructor; cbn [pc machine].
  - reflexivity.
  - exact Pushed.
  - exact Stack.
  - rewrite call_stack.
    change (sub (regs d RSP) (W 8) = sub (sub (regs origin RSP) (W 48)) (W 8)).
    now rewrite SP.
  - exact Distance.
  - rewrite Distance. lia.
  - exact Table.
  - rewrite call_register by discriminate. rewrite burned_positive_value by lia. lia.
  - exact Tier.
  - exact Arg.
  - apply call_return_word.
  - exact (reader_call_slot (burned d) (internNanonOffset b 274) 0 nanonHash ltac:(lia)
      (nl_hash _ _ _ _ _ _ Locals)).
  - exact (reader_call_slot (burned d) (internNanonOffset b 274) 6 ret ltac:(lia)
      (nl_ret _ _ _ _ _ _ Locals)).
  - exact Vec.
  - exact Kept.
  - intros i v Cell. rewrite (full_memory (call_effects (burned d) (internNanonOffset b 274))).
    + exact (Image i v Cell).
    + intro Hit. apply (Apart i).
      * change (i < List.length (map B internNanonBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (@call_region_stack G (burned d) 6 Bounds Room _ Hit).
  - exists d. split; [exact Locals|reflexivity].
Qed.

Lemma push_call b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> U (regs d R14) = 4611686018427366517 ->
  regs d RDI = W 0 -> regs d R8 = W 7 ->
  resume 3 (AtNanonPush b G m ret origin) (State d (internNanonOffset b 259)).
Proof.
  intros Layout Apart Locals Fuel Tier Arg.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nn_image _ _ _ _ _ Frame) as Image.
  eapply (resume_step b _ _ d _ _ _ (intern_nanon_op_259 b) (decoded_259 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (resume 2 (AtNanonPush b G m ret origin) (State (burned d) (internNanonOffset b 263))).
  eapply (resume_step b _ _ (burned d) _ _ _ (intern_nanon_op_263 b) (decoded_263 b));
    [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (resume_step b _ _ (burned d) _ _ _ (intern_nanon_op_269 b) (decoded_269 b));
    [exact Image|].
  cbn [interp]. refine (call_write _ (burned d) (internNanonOffset b 274) (nanonPushPC b) _ _).
  - exact (@call_owned G m (burned d) 6 Layout (nn_memory _ _ _ _ _ Frame)
      (nn_bounds _ _ _ _ _ Frame) (nn_room _ _ _ _ _ Frame)).
  - exact (nanon_push_post b G m ret origin d Layout Apart Locals Fuel Tier Arg).
Qed.

Lemma push_args b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> U (regs d R14) = 4611686018427366517 ->
  NameSlot d 4 (W 7) ->
  resume 5 (AtNanonPush b G m ret origin) (State d (internNanonOffset b 247)).
Proof.
  intros Layout Apart Locals Fuel Home.
  pose proof (nn_image _ _ _ _ _ (nl_frame _ _ _ _ _ _ Locals)) as Image.
  eapply (resume_step b _ _ d _ _ _ (intern_nanon_op_247 b) (decoded_247 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (x := setReg d RDI (W 0)).
  eapply (resume_step b _ _ x _ _ _ (intern_nanon_op_254 b) (decoded_254 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 7)).
  split; [rewrite sp32; exact Home|]. rewrite W_U, writeReg64. cbn [All].
  pose (y := setReg x R8 (W 7)).
  assert (Stable : Unchanged d y) by (constructor; reflexivity).
  exact (push_call b G m ret origin y Layout Apart
    (locals_same b G m ret origin d y Locals Stable) Fuel eq_refl eq_refl).
Qed.

Theorem persistent_call b G input pins ret origin d :
  LayoutOk G -> layoutTable G = checkerTable -> InternNanonOffStack b G ->
  NanonLocals b G (presized input pins) ret origin d ->
  U (regs d R14) = 4611686018427366517 -> regs d RAX = W 0 -> regs d RDI = W 0 ->
  regs d R8 = W 7 -> regs d R9 = W 0 ->
  resume 14 (AtNanonPush b G (presized input pins) ret origin) (State d (afterNanonFind b)).
Proof.
  intros Layout Table Apart Locals Fuel Miss Index Home Gen.
  apply (spill b G (presized input pins) ret origin d 10 _ Layout Apart Locals
    Miss Index Home Gen).
  intros x L1 F1 Hit1 Home1.
  apply (persistent b G (presized input pins) ret origin x 5 _ Layout Table
    (scratch_flag input pins) L1 Hit1 Home1).
  intros y L2 F2 Home2.
  apply (push_args b G (presized input pins) ret origin y Layout Apart L2); [|exact Home2].
  now rewrite F2, F1.
Qed.

End X64NanonPersistentCall.
