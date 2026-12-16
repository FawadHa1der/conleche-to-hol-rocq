(** Skip growth since (8 + 0) * 3 >= (0 + 1) << 2.
    Reload the new index from the stack and take the actual RET back
    to offset 274 of ca_f_intern_nanon. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame X64NanonPushReads AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame X64NanonPushReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPushReturn.
Local Opaque Nat.pow abiSz abiWords checkerTable presized load.

Lemma no_growth b G input pins origin d n Q :
  Live b G (nanonPushed input pins) origin 8 d ->
  (forall t, Live b G (nanonPushed input pins) origin 8 t ->
    resume n Q (State t (pushPC b 2871))) ->
  resume (8+n) Q (State d (pushPC b 328)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_328 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp40; exact (live_saved _ _ _ _ _ _ Live0 5%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p328 := setReg d RAX (W 0)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 d p328 Live0
    ltac:(constructor; reflexivity) eq_refl) as L328.
  eapply (push_step b _ _ p328 _ _ _ _ (op_333 b));
    [exact (live_image _ _ _ _ _ _ L328)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p333 := setReg (setFlags p328 (addFlags (W 8) (W 0) (W 8))) RAX (W 8)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p328 p333 L328
    ltac:(constructor; reflexivity) eq_refl) as L333.
  eapply (push_step b _ _ p333 _ _ _ _ (op_337 b));
    [exact (live_image _ _ _ _ _ _ L333)|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  cbn [undefinedProduct All]. intros sf337 zf337 af337 pf337.
  pose (p337 := setFlags (setReg p333 RAX (W 24)) (Flags false pf337 af337 zf337 sf337 false)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p333 p337 L333
    ltac:(constructor; reflexivity) eq_refl) as L337.
  eapply (push_step b _ _ p337 _ _ _ _ (op_341 b));
    [exact (live_image _ _ _ _ _ _ L337)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ L337 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p341 := setReg p337 RCX (W 0)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p337 p341 L337
    ltac:(constructor; reflexivity) eq_refl) as L341.
  eapply (push_step b _ _ p341 _ _ _ _ (op_346 b));
    [exact (live_image _ _ _ _ _ _ L341)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p346 := setReg (setFlags p341 (addFlags (W 1) (W 0) (W 1))) RCX (W 1)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p341 p346 L341
    ltac:(constructor; reflexivity) eq_refl) as L346.
  eapply (push_step b _ _ p346 _ _ _ _ (op_350 b));
    [exact (live_image _ _ _ _ _ _ L346)|].
  cbn [interp]. rewrite readReg64.
  change (shiftCount p346 (CImm 2)) with 2.
  change (2 =? 0) with false. change (2 =? 1) with false.
  cbn [All]. intros af350 ofl350. rewrite writeReg64. cbn [All].
  pose (p350 := setReg (setFlags p346 (fromResult (W 4) false af350 ofl350)) RCX (W 4)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p346 p350 L346
    ltac:(constructor; reflexivity) eq_refl) as L350.
  eapply (push_step b _ _ p350 _ _ _ _ (op_354 b));
    [exact (live_image _ _ _ _ _ _ L350)|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (p354 := setFlags p350 (subFlags (W 24) (W 4) (sub (W 24) (W 4)))).
  pose proof (live_same b G (nanonPushed input pins) origin 8 p350 p354 L350
    ltac:(constructor; reflexivity) eq_refl) as L354.
  eapply (push_step b _ _ p354 _ _ _ _ (op_357 b));
    [exact (live_image _ _ _ _ _ _ L354)|].
  cbn [interp]. change (test CAE (status p354)) with true. cbn [All].
  exact (Next p354 L354).
Qed.

Record Pushed b G input pins origin s : Prop := {
  out_pc : pc s = internNanonOffset b 274;
  out_mem : MemRel G (nanonPushed input pins) (dmem (machine s));
  out_sp : regs (machine s) RSP = add (regs origin RSP) (W 8);
  out_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  out_fuel : regs (machine s) R14 = regs origin R14;
  out_vec : zmms (machine s) = zmms origin;
  out_keep : Kept G origin (machine s);
  out_rax : regs (machine s) RAX = W 0
}.

Definition release d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 216) sp (add (W 216) sp))) RSP (add (W 216) sp).
Definition pop d := setReg d RSP (add (regs d RSP) (W 8)).

Lemma release_sp d : regs (release d) RSP = offset (regs d RSP) 216.
Proof.
  change (add (W 216) (regs d RSP) = offset (regs d RSP) 216).
  rewrite add_comm. reflexivity.
Qed.

Lemma returned b G input pins origin d :
  Live b G (nanonPushed input pins) origin 8 d -> regs d RAX = W 0 ->
  Pushed b G input pins origin (State (pop (release d)) (internNanonOffset b 274)).
Proof.
  intros [_ _ _ M _ _ SP Table _ Fuel Vec Keep _ _ _] Zero.
  constructor; cbn [pc machine].
  - reflexivity.
  - exact M.
  - change (add (add (W 216) (regs d RSP)) (W 8) = add (regs origin RSP) (W 8)).
    rewrite SP, (add_comm (W 216)), sub_add_restore. reflexivity.
  - exact Table.
  - exact Fuel.
  - exact Vec.
  - exact Keep.
  - exact Zero.
Qed.

Lemma tail_return b G input pins origin d :
  Live b G (nanonPushed input pins) origin 8 d ->
  resume 4 (Pushed b G input pins origin) (State d (pushPC b 2871)).
Proof.
  intro Live0.
  eapply (push_step b _ _ d _ _ _ _ (op_2871 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ Live0 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p2871 := setReg d RAX (W 0)).
  pose proof (live_same b G (nanonPushed input pins) origin 8 d p2871 Live0
    ltac:(constructor; reflexivity) eq_refl) as L2871.
  eapply (push_step b _ _ p2871 _ _ _ _ (op_2876 b));
    [exact (live_image _ _ _ _ _ _ L2871)|].
  cbn [interp All].
  eapply (push_step b _ _ p2871 _ _ _ _ (op_2885 b));
    [exact (live_image _ _ _ _ _ _ L2871)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (push_step b _ _ (release p2871) _ _ _ _ (op_2892 b));
    [exact (live_image _ _ _ _ _ _ L2871)|].
  cbn [interp]. apply readMem_wp. exists (U (internNanonOffset b 274)).
  split; [rewrite release_sp; exact (live_ret _ _ _ _ _ _ L2871)|].
  rewrite W_U. exact (returned b G input pins origin p2871 L2871 eq_refl).
Qed.

End X64NanonPushReturn.
