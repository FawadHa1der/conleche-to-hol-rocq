(** Insert the first (index, tag) pair at words 16 and 17.
    Propagate the exact post-record heap through both writes and update
    CTL[34]. All multiplication and shift flag choices are universal. *)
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
Module X64NanonPushInsert.
Local Opaque Nat.pow abiSz abiWords checkerTable presized load.

Lemma sp56 d : addr d (slot RSP 56) = offset (regs d RSP) 56.
Proof. exact (pin_sp_address d 56). Qed.

Lemma offset_ready b G input pins origin d n Q :
  Live b G (recorded input pins) origin 6 d ->
  (forall t, Live b G (recorded input pins) origin 8 t -> regs t R10 = W 0 ->
    resume n Q (State t (pushPC b 196))) ->
  resume (5+n) Q (State d (pushPC b 168)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_168 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (p168 := setReg d R10 (W 0)).
  pose proof (live_same b G (recorded input pins) origin 6 d p168 Live0
    ltac:(constructor; reflexivity) eq_refl) as L168.
  eapply (push_step b _ _ p168 _ _ _ _ (op_175 b));
    [exact (live_image _ _ _ _ _ _ L168)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [ exact (slot_pointer b G _ origin 6 p168 L168) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p175 := setReg p168 RAX (headerBase G 34)).
  pose proof (live_same b G (recorded input pins) origin 6 p168 p175 L168
    ltac:(constructor; reflexivity) eq_refl) as L175.
  eapply (push_step b _ _ p175 _ _ _ _ (op_183 b));
    [exact (live_image _ _ _ _ _ _ L175)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ exact (slot_offset b G input pins origin 6 p175 L175 eq_refl) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p183 := setReg p175 RAX (W 0)).
  pose proof (live_same b G (recorded input pins) origin 6 p175 p183 L175
    ltac:(constructor; reflexivity) eq_refl) as L183.
  eapply (push_step b _ _ p183 _ _ _ _ (op_187 b));
    [exact (live_image _ _ _ _ _ _ L183)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p187 := setReg (setFlags p183 (addFlags (W 2) (W 0) (W 2))) RAX (W 2)).
  pose proof (live_same b G (recorded input pins) origin 6 p183 p187 L183
    ltac:(constructor; reflexivity) eq_refl) as L187.
  eapply (push_step b _ _ p187 _ _ _ _ (op_191 b));
    [exact (live_image _ _ _ _ _ _ L187)|].
  assert (Value191 : regs p187 RAX = W 2) by (reflexivity).
  cbn [interp readOp]. rewrite readReg64, Value191. cbn [writeRM]. rewrite sp56.
  apply writeMem_wp.
  destruct (save b G (recorded input pins) origin 6 p187 7 (W 2) L187
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned191 L191].
  split; [exact Owned191|].
  pose (p191 := pinWrite p187 56 (W 2)).
  exact (Next p191 L191 eq_refl).
Qed.

Lemma entry_words b G input pins origin d n Q :
  Live b G (recorded input pins) origin 8 d -> regs d R10 = W 0 ->
  (forall t, Live b G (recorded input pins) origin 8 t -> regs t R10 = W 0 ->
    regs t RAX = W 1 -> regs t RCX = W 16 ->
    resume n Q (State t (pushPC b 230))) ->
  resume (7+n) Q (State d (pushPC b 196)).
Proof.
  intros Live0 Ten Next.
  eapply (push_step b _ _ d _ _ _ _ (op_196 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ exact (generation b G input pins origin 8 d Live0) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p196 := setReg d RAX (W 0)).
  pose proof (live_same b G (recorded input pins) origin 8 d p196 Live0
    ltac:(constructor; reflexivity) eq_refl) as L196.
  eapply (push_step b _ _ p196 _ _ _ _ (op_203 b));
    [exact (live_image _ _ _ _ _ _ L196)|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 0)).
  split; [ rewrite name_sp0; exact (live_saved _ _ _ _ _ _ L196 0%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U.
  cbn [undefinedProduct All]. intros sf203 zf203 af203 pf203.
  pose (p203 := setFlags (setReg p196 RAX (W 0)) (Flags false pf203 af203 zf203 sf203 false)).
  pose proof (live_same b G (recorded input pins) origin 8 p196 p203 L196
    ltac:(constructor; reflexivity) eq_refl) as L203.
  eapply (push_step b _ _ p203 _ _ _ _ (op_208 b));
    [exact (live_image _ _ _ _ _ _ L203)|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ L203 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, readReg64, writeReg64. cbn [All].
  pose (p208 := setReg (setFlags p203 (addFlags (W 0) (W 0) (W 0))) RAX (W 0)).
  pose proof (live_same b G (recorded input pins) origin 8 p203 p208 L203
    ltac:(constructor; reflexivity) eq_refl) as L208.
  eapply (push_step b _ _ p208 _ _ _ _ (op_213 b));
    [exact (live_image _ _ _ _ _ _ L208)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p213 := setReg (setFlags p208 (addFlags (W 1) (W 0) (W 1))) RAX (W 1)).
  pose proof (live_same b G (recorded input pins) origin 8 p208 p213 L208
    ltac:(constructor; reflexivity) eq_refl) as L213.
  eapply (push_step b _ _ p213 _ _ _ _ (op_217 b));
    [exact (live_image _ _ _ _ _ _ L213)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 7)).
  split; [ rewrite name_sp8; exact (live_saved _ _ _ _ _ _ L213 1%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p217 := setReg p213 RCX (W 7)).
  pose proof (live_same b G (recorded input pins) origin 8 p213 p217 L213
    ltac:(constructor; reflexivity) eq_refl) as L217.
  eapply (push_step b _ _ p217 _ _ _ _ (op_222 b));
    [exact (live_image _ _ _ _ _ _ L217)|].
  cbn [interp]. rewrite readReg64.
  change (shiftCount p217 (CImm 1)) with 1.
  change (1 =? 0) with false. change (1 =? 1) with true.
  cbn [All]. intros af222. rewrite writeReg64. cbn [All].
  pose (p222 := setReg (setFlags p217 (fromResult (W 14) false af222 false)) RCX (W 14)).
  pose proof (live_same b G (recorded input pins) origin 8 p217 p222 L217
    ltac:(constructor; reflexivity) eq_refl) as L222.
  eapply (push_step b _ _ p222 _ _ _ _ (op_225 b));
    [exact (live_image _ _ _ _ _ _ L222)|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 2)).
  split; [ rewrite sp56; exact (live_saved _ _ _ _ _ _ L222 7%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, readReg64, writeReg64. cbn [All].
  pose (p225 := setReg (setFlags p222 (addFlags (W 2) (W 14) (W 16))) RCX (W 16)).
  pose proof (live_same b G (recorded input pins) origin 8 p222 p225 L222
    ltac:(constructor; reflexivity) eq_refl) as L225.
  exact (Next p225 L225 Ten eq_refl eq_refl).
Qed.

Lemma slot_first b G input pins origin d n Q :
  Live b G (recorded input pins) origin 8 d -> regs d R10 = W 0 ->
  regs d RAX = W 1 -> regs d RCX = W 16 ->
  (forall t, Live b G (tagged input pins) origin 8 t -> regs t R10 = W 0 ->
    resume n Q (State t (pushPC b 256))) ->
  resume (4+n) Q (State d (pushPC b 230)).
Proof.
  intros Live0 Ten One Sixteen Next.
  assert (Length : Z.of_nat (List.length (AguaL.words (recorded input pins)
    (AguaL.tier0 34))) = 4294967296).
  { unfold recorded. rewrite size_set64. exact (proj2 (proj2 (old_sizes input pins))). }
  eapply (push_step b _ _ d _ _ _ _ (op_230 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp]. rewrite readReg64, Sixteen. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 4294967296)).
  split; [exact (slot_length b G _ origin 8 d Live0 Length)|]. rewrite W_U. cbn [All].
  pose (p230 := setFlags d (subFlags (W 16) (W 4294967296) (sub (W 16) (W 4294967296)))).
  pose proof (live_same b G (recorded input pins) origin 8 d p230 Live0
    ltac:(constructor; reflexivity) eq_refl) as L230.
  eapply (push_step b _ _ p230 _ _ _ _ (op_238 b));
    [exact (live_image _ _ _ _ _ _ L230)|].
  cbn [interp]. change (test CAE (status p230)) with false. cbn [All].
  eapply (push_step b _ _ p230 _ _ _ _ (op_244 b));
    [exact (live_image _ _ _ _ _ _ L230)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [ exact (slot_pointer b G _ origin 8 p230 L230) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p244 := setReg p230 RDX (headerBase G 34)).
  pose proof (live_same b G (recorded input pins) origin 8 p230 p244 L230
    ltac:(constructor; reflexivity) eq_refl) as L244.
  eapply (push_step b _ _ p244 _ _ _ _ (op_252 b));
    [exact (live_image _ _ _ _ _ _ L244)|].
  assert (Value252 : regs p244 RAX = W 1) by (exact One).
  cbn [interp readOp]. rewrite readReg64, Value252. cbn [writeRM].
  rewrite (slot_addr G p244 RDX RCX 16 eq_refl Sixteen ltac:(unfold wordModulus; lia)).
  apply writeMem_wp.
  assert (Bound252 : (16 < List.length (AguaL.words (recorded input pins) (AguaL.tier0 34)))%nat).
  { lia. }
  destruct (write b G (recorded input pins) origin 8 p244 34 16 (W 1) L244
    ltac:(lia) ltac:(unfold Touched; lia) Bound252) as [Owned252 L252].
  split; [exact Owned252|].
  pose (p252 := heapWrite G p244 34 16 (W 1)).
  exact (Next p252 L252 Ten).
Qed.

Lemma slot_second b G input pins origin d n Q :
  Live b G (tagged input pins) origin 8 d -> regs d R10 = W 0 ->
  (forall t, Live b G (filled input pins) origin 8 t ->
    resume n Q (State t (pushPC b 299))) ->
  resume (8+n) Q (State d (pushPC b 256)).
Proof.
  intros Live0 Ten Next.
  assert (Length : Z.of_nat (List.length (AguaL.words (tagged input pins)
    (AguaL.tier0 34))) = 4294967296).
  { unfold tagged, recorded. rewrite !size_set64. exact (proj2 (proj2 (old_sizes input pins))). }
  eapply (push_step b _ _ d _ _ _ _ (op_256 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 7)).
  split; [ rewrite name_sp8; exact (live_saved _ _ _ _ _ _ Live0 1%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p256 := setReg d RAX (W 7)).
  pose proof (live_same b G (tagged input pins) origin 8 d p256 Live0
    ltac:(constructor; reflexivity) eq_refl) as L256.
  eapply (push_step b _ _ p256 _ _ _ _ (op_261 b));
    [exact (live_image _ _ _ _ _ _ L256)|].
  cbn [interp]. rewrite readReg64.
  change (shiftCount p256 (CImm 1)) with 1.
  change (1 =? 0) with false. change (1 =? 1) with true.
  cbn [All]. intros af261. rewrite writeReg64. cbn [All].
  pose (p261 := setReg (setFlags p256 (fromResult (W 14) false af261 false)) RAX (W 14)).
  pose proof (live_same b G (tagged input pins) origin 8 p256 p261 L256
    ltac:(constructor; reflexivity) eq_refl) as L261.
  eapply (push_step b _ _ p261 _ _ _ _ (op_264 b));
    [exact (live_image _ _ _ _ _ _ L261)|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 2)).
  split; [ rewrite sp56; exact (live_saved _ _ _ _ _ _ L261 7%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, readReg64, writeReg64. cbn [All].
  pose (p264 := setReg (setFlags p261 (addFlags (W 2) (W 14) (W 16))) RAX (W 16)).
  pose proof (live_same b G (tagged input pins) origin 8 p261 p264 L261
    ltac:(constructor; reflexivity) eq_refl) as L264.
  eapply (push_step b _ _ p264 _ _ _ _ (op_269 b));
    [exact (live_image _ _ _ _ _ _ L264)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p269 := setReg (setFlags p264 (addFlags (W 1) (W 16) (W 17))) RAX (W 17)).
  pose proof (live_same b G (tagged input pins) origin 8 p264 p269 L264
    ltac:(constructor; reflexivity) eq_refl) as L269.
  eapply (push_step b _ _ p269 _ _ _ _ (op_273 b));
    [exact (live_image _ _ _ _ _ _ L269)|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 4294967296)).
  split; [ exact (slot_length b G _ origin 8 p269 L269 Length) |]. rewrite W_U. cbn [All].
  pose (p273 := setFlags p269 (subFlags (W 17) (W 4294967296) (sub (W 17) (W 4294967296)))).
  pose proof (live_same b G (tagged input pins) origin 8 p269 p273 L269
    ltac:(constructor; reflexivity) eq_refl) as L273.
  eapply (push_step b _ _ p273 _ _ _ _ (op_281 b));
    [exact (live_image _ _ _ _ _ _ L273)|].
  cbn [interp]. change (test CAE (status p273)) with false. cbn [All].
  eapply (push_step b _ _ p273 _ _ _ _ (op_287 b));
    [exact (live_image _ _ _ _ _ _ L273)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [ exact (slot_pointer b G _ origin 8 p273 L273) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p287 := setReg p273 RCX (headerBase G 34)).
  pose proof (live_same b G (tagged input pins) origin 8 p273 p287 L273
    ltac:(constructor; reflexivity) eq_refl) as L287.
  eapply (push_step b _ _ p287 _ _ _ _ (op_295 b));
    [exact (live_image _ _ _ _ _ _ L287)|].
  assert (Value295 : regs p287 R10 = W 0) by (exact Ten).
  cbn [interp readOp]. rewrite readReg64, Value295. cbn [writeRM].
  rewrite (slot_addr G p287 RCX RAX 17 eq_refl eq_refl ltac:(unfold wordModulus; lia)).
  apply writeMem_wp.
  assert (Bound295 : (17 < List.length (AguaL.words (tagged input pins) (AguaL.tier0 34)))%nat).
  { lia. }
  destruct (write b G (tagged input pins) origin 8 p287 34 17 (W 0) L287
    ltac:(lia) ltac:(unfold Touched; lia) Bound295) as [Owned295 L295].
  split; [exact Owned295|].
  pose (p295 := heapWrite G p287 34 17 (W 0)).
  exact (Next p295 L295).
Qed.

Lemma advance b G input pins origin d n Q :
  Live b G (filled input pins) origin 8 d ->
  (forall t, Live b G (nanonPushed input pins) origin 8 t ->
    resume n Q (State t (pushPC b 328))) ->
  resume (6+n) Q (State d (pushPC b 299)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_299 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ Live0 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p299 := setReg d RAX (W 0)).
  pose proof (live_same b G (filled input pins) origin 8 d p299 Live0
    ltac:(constructor; reflexivity) eq_refl) as L299.
  eapply (push_step b _ _ p299 _ _ _ _ (op_304 b));
    [exact (live_image _ _ _ _ _ _ L299)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p304 := setReg (setFlags p299 (addFlags (W 1) (W 0) (W 1))) RAX (W 1)).
  pose proof (live_same b G (filled input pins) origin 8 p299 p304 L299
    ltac:(constructor; reflexivity) eq_refl) as L304.
  eapply (push_step b _ _ p304 _ _ _ _ (op_308 b));
    [exact (live_image _ _ _ _ _ _ L304)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite name_sp0; exact (live_saved _ _ _ _ _ _ L304 0%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p308 := setReg p304 RCX (W 0)).
  pose proof (live_same b G (filled input pins) origin 8 p304 p308 L304
    ltac:(constructor; reflexivity) eq_refl) as L308.
  eapply (push_step b _ _ p308 _ _ _ _ (op_312 b));
    [exact (live_image _ _ _ _ _ _ L308)|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  pose (p312 := setReg (setFlags p308 (fromResult (W 0) false af false)) RCX (W 0)).
  pose proof (live_same b G (filled input pins) origin 8 p308 p312 L308
    ltac:(constructor; reflexivity) eq_refl) as L312.
  eapply (push_step b _ _ p312 _ _ _ _ (op_316 b));
    [exact (live_image _ _ _ _ _ _ L312)|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (p316 := setReg (setFlags p312 (addFlags (W 34) (W 0) (W 34))) RCX (W 34)).
  pose proof (live_same b G (filled input pins) origin 8 p312 p316 L312
    ltac:(constructor; reflexivity) eq_refl) as L316.
  eapply (push_step b _ _ p316 _ _ _ _ (op_320 b));
    [exact (live_image _ _ _ _ _ _ L316)|].
  assert (Value320 : regs p316 RAX = W 1) by (reflexivity).
  cbn [interp readOp]. rewrite readReg64, Value320. cbn [writeRM].
  rewrite (count_addr G p316 RCX (live_ok _ _ _ _ _ _ L316)
    (live_table _ _ _ _ _ _ L316) (live_base _ _ _ _ _ _ L316) eq_refl).
  apply writeMem_wp.
  assert (Bound320 : (34 < List.length (AguaL.words (filled input pins) (AguaL.tier0 1)))%nat).
  { unfold filled, tagged, recorded. rewrite !size_set64.
    pose proof (proj1 (old_sizes input pins)). lia. }
  destruct (write b G (filled input pins) origin 8 p316 1 34 (W 1) L316
    ltac:(lia) ltac:(unfold Touched; lia) Bound320) as [Owned320 L320].
  split; [exact Owned320|].
  pose (p320 := heapWrite G p316 1 34 (W 1)).
  exact (Next p320 L320).
Qed.

End X64NanonPushInsert.
