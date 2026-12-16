(** Execute the native 216-byte reservation, argument spills and
    three guards through the first persistent record write. *)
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
Module X64NanonPushHead.
Local Opaque Nat.pow abiSz abiWords checkerTable presized load.

Lemma ret_slot origin d ret :
  regs d RSP = sub (regs origin RSP) (W 216) ->
  load 8 (dmem d) (regs origin RSP) = Some (U ret) -> NameSlot d 27 ret.
Proof.
  intros SP Read. unfold NameSlot. rewrite SP.
  change (load 8 (dmem d) (add (sub (regs origin RSP) (W 216)) (W 216)) = Some (U ret)).
  now rewrite sub_add_restore.
Qed.

Definition reserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 216) (sub old (W 216)))) RSP (sub old (W 216)).

Lemma reserved_bounds G d :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 216 <= U (regs d RSP) ->
  FrameBounds G (reserved d) 27.
Proof.
  intros Bounds Space.
  assert (New : U (regs (reserved d) RSP) = U (regs d RSP) - 216).
  { change (U (sub (regs d RSP) (W 216)) = U (regs d RSP) - 216).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop.
  rewrite New. lia.
Qed.


Local Lemma with_rsp G d t n :
  regs t RSP = regs d RSP -> FrameBounds G d n -> FrameBounds G t n.
Proof. unfold FrameBounds, frameTop. intros Same. now rewrite Same. Qed.

Local Lemma zero_mask d r : regs d r = W 0 ->
  W (Z.land (U (regs d r)) (U (W 1))) = W 0.
Proof. intro Zero. rewrite Zero. reflexivity. Qed.

Local Lemma masked_regs d flags a v :
  regs (setReg (setFlags (setReg d RSI a) flags) RSI v) RDI = regs d RDI.
Proof. reflexivity. Qed.

Local Lemma saved_index d flags a v :
  regs (pinWrite (setReg (setFlags (setReg (reserved d) RSI a) flags) RSI v) 0 (W 0)) R8 =
  regs d R8.
Proof. reflexivity. Qed.

Lemma enter b G input pins ret caller d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> Placed b G ->
  AtNanonPush b G (presized input pins) ret caller (State d (nanonPushPC b)) ->
  PushImage b (dmem d) ->
  (forall t, Live b G (presized input pins) d 2 t ->
    resume n Q (State t (pushPC b 23))) ->
  resume (5+n) Q (State d (nanonPushPC b)).
Proof.
  intros Layout Table Apart At Image Next.
  pose proof (push_space _ _ _ _ _ _ At) as Space. cbn [machine] in Space.
  pose (x := reserved d).
  assert (Tier : regs x RDI = W 0) by exact (push_tier _ _ _ _ _ _ At).
  rewrite <- start_pc.
  eapply (push_step b _ _ d _ _ _ _ (op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (push_step b _ _ x _ _ _ _ (op_7 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Tier, writeReg64. cbn [All].
  eapply (push_step b _ _ (setReg x RSI (W 0)) _ _ _ _ (op_10 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  rewrite (zero_mask (setReg x RSI (W 0)) RSI eq_refl).
  pose (y := setReg (setFlags (setReg x RSI (W 0)) (fromResult (W 0) false af false))
    RSI (W 0)).
  assert (Live0 : Live b G (presized input pins) d 0 y).
  { constructor.
    - exact Layout.
    - exact Table.
    - exact Apart.
    - exact (push_memory _ _ _ _ _ _ At).
    - exact (with_rsp G x y 27 eq_refl
        (reserved_bounds G d (push_bounds _ _ _ _ _ _ At) Space)).
    - exact Space.
    - reflexivity.
    - exact (push_table _ _ _ _ _ _ At).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros q Safe Arrays. reflexivity.
    - exact Image.
    - intros j J. lia.
    - exact (ret_slot d y (internNanonOffset b 274) eq_refl (push_return _ _ _ _ _ _ At)). }
  pose (origin := d).
  eapply (push_step b _ _ y _ _ _ _ (op_14 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  assert (Value14 : regs y RDI = W 0).
  { unfold y. rewrite masked_regs. exact Tier. }
  cbn [interp readOp]. rewrite readReg64, Value14. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp.
  destruct (save b G (presized input pins) origin 0 y 0 (W 0) Live0
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned14 L14].
  split; [exact Owned14|].
  pose (p14 := pinWrite y 0 (W 0)).
  eapply (push_step b _ _ p14 _ _ _ _ (op_18 b));
    [exact (live_image _ _ _ _ _ _ L14)|].
  assert (Value18 : regs p14 R8 = W 7).
  { unfold p14, y, x. rewrite saved_index. exact (push_index _ _ _ _ _ _ At). }
  cbn [interp readOp]. rewrite readReg64, Value18. cbn [writeRM]. rewrite name_sp8.
  apply writeMem_wp.
  destruct (save b G (presized input pins) origin 1 p14 1 (W 7) L14
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned18 L18].
  split; [exact Owned18|].
  pose (p18 := pinWrite p14 8 (W 7)).
  exact (Next p18 L18).
Qed.

Lemma counter b G input pins origin d n Q :
  Live b G (presized input pins) origin 2 d ->
  (forall t, Live b G (presized input pins) origin 3 t ->
    resume n Q (State t (pushPC b 60))) ->
  resume (6+n) Q (State d (pushPC b 23)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_23 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (p23 := setReg d RAX (W 34)).
  pose proof (live_same b G (presized input pins) origin 2 d p23 Live0
    ltac:(constructor; reflexivity) eq_refl) as L23.
  eapply (push_step b _ _ p23 _ _ _ _ (op_30 b));
    [exact (live_image _ _ _ _ _ _ L23)|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite name_sp0; exact (live_saved _ _ _ _ _ _ L23 0%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, readReg64, writeReg64. cbn [All].
  pose (p30 := setReg (setFlags p23 (addFlags (W 0) (W 34) (W 34))) RAX (W 34)).
  pose proof (live_same b G (presized input pins) origin 2 p23 p30 L23
    ltac:(constructor; reflexivity) eq_refl) as L30.
  eapply (push_step b _ _ p30 _ _ _ _ (op_34 b));
    [exact (live_image _ _ _ _ _ _ L30)|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 256)).
  split; [ exact (counter_length b G input pins origin 2 p30 L30) |]. rewrite W_U. cbn [All].
  pose (p34 := setFlags p30 (subFlags (W 34) (W 256) (sub (W 34) (W 256)))).
  pose proof (live_same b G (presized input pins) origin 2 p30 p34 L30
    ltac:(constructor; reflexivity) eq_refl) as L34.
  eapply (push_step b _ _ p34 _ _ _ _ (op_41 b));
    [exact (live_image _ _ _ _ _ _ L34)|].
  cbn [interp]. change (test CAE (status p34)) with false. cbn [All].
  eapply (push_step b _ _ p34 _ _ _ _ (op_47 b));
    [exact (live_image _ _ _ _ _ _ L34)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ exact (counter_value b G input pins origin 2 p34 L34 eq_refl) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p47 := setReg p34 RAX (W 0)).
  pose proof (live_same b G (presized input pins) origin 2 p34 p47 L34
    ltac:(constructor; reflexivity) eq_refl) as L47.
  eapply (push_step b _ _ p47 _ _ _ _ (op_55 b));
    [exact (live_image _ _ _ _ _ _ L47)|].
  assert (Value55 : regs p47 RAX = W 0) by (reflexivity).
  cbn [interp readOp]. rewrite readReg64, Value55. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp.
  destruct (save b G (presized input pins) origin 2 p47 2 (W 0) L47
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned55 L55].
  split; [exact Owned55|].
  pose (p55 := pinWrite p47 16 (W 0)).
  exact (Next p55 L55).
Qed.

Lemma room b G input pins origin d n Q :
  Live b G (presized input pins) origin 3 d ->
  (forall t, Live b G (presized input pins) origin 3 t ->
    resume n Q (State t (pushPC b 107))) ->
  resume (5+n) Q (State d (pushPC b 60)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_60 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ Live0 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U. cbn [readOp All].
  pose (p60 := setFlags d (subFlags (W 0) (W 67108864) (sub (W 0) (W 67108864)))).
  pose proof (live_same b G (presized input pins) origin 3 d p60 Live0
    ltac:(constructor; reflexivity) eq_refl) as L60.
  eapply (push_step b _ _ p60 _ _ _ _ (op_69 b));
    [exact (live_image _ _ _ _ _ _ L60)|].
  cbn [interp]. change (test CAE (status p60)) with false. cbn [All].
  eapply (push_step b _ _ p60 _ _ _ _ (op_75 b));
    [exact (live_image _ _ _ _ _ _ L60)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 4294967296)).
  split; [ exact (record_length b G input pins origin 3 p60 L60) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p75 := setReg p60 RAX (W 4294967296)).
  pose proof (live_same b G (presized input pins) origin 3 p60 p75 L60
    ltac:(constructor; reflexivity) eq_refl) as L75.
  eapply (push_step b _ _ p75 _ _ _ _ (op_83 b));
    [exact (live_image _ _ _ _ _ _ L75)|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ L75 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U. cbn [All].
  pose (p83 := setFlags p75 (subFlags (W 4294967296) (W 0) (sub (W 4294967296) (W 0)))).
  pose proof (live_same b G (presized input pins) origin 3 p75 p83 L75
    ltac:(constructor; reflexivity) eq_refl) as L83.
  eapply (push_step b _ _ p83 _ _ _ _ (op_88 b));
    [exact (live_image _ _ _ _ _ _ L83)|].
  cbn [interp]. change (test CA (status p83)) with true. cbn [All].
  exact (Next p83 L83).
Qed.

Lemma header b G input pins origin d n Q :
  Live b G (presized input pins) origin 3 d ->
  (forall t, Live b G (presized input pins) origin 6 t ->
    resume n Q (State t (pushPC b 133))) ->
  resume (5+n) Q (State d (pushPC b 107)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_107 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite pin_sp16; exact (live_saved _ _ _ _ _ _ Live0 2%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p107 := setReg d RAX (W 0)).
  pose proof (live_same b G (presized input pins) origin 3 d p107 Live0
    ltac:(constructor; reflexivity) eq_refl) as L107.
  eapply (push_step b _ _ p107 _ _ _ _ (op_112 b));
    [exact (live_image _ _ _ _ _ _ L107)|].
  assert (Value112 : regs p107 RAX = W 0) by (reflexivity).
  cbn [interp readOp]. rewrite readReg64, Value112. cbn [writeRM]. rewrite name_sp24.
  apply writeMem_wp.
  destruct (save b G (presized input pins) origin 3 p107 3 (W 0) L107
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned112 L112].
  split; [exact Owned112|].
  pose (p112 := pinWrite p107 24 (W 0)).
  eapply (push_step b _ _ p112 _ _ _ _ (op_117 b));
    [exact (live_image _ _ _ _ _ _ L112)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [ exact (slot_pointer b G _ origin 4 p112 L112) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p117 := setReg p112 RAX (headerBase G 34)).
  pose proof (live_same b G (presized input pins) origin 4 p112 p117 L112
    ltac:(constructor; reflexivity) eq_refl) as L117.
  eapply (push_step b _ _ p117 _ _ _ _ (op_125 b));
    [exact (live_image _ _ _ _ _ _ L117)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ exact (slot_header b G input pins origin 4 p117 L117 eq_refl) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p125 := setReg p117 RAX (W 0)).
  pose proof (live_same b G (presized input pins) origin 4 p117 p125 L117
    ltac:(constructor; reflexivity) eq_refl) as L125.
  eapply (push_step b _ _ p125 _ _ _ _ (op_128 b));
    [exact (live_image _ _ _ _ _ _ L125)|].
  assert (Value128 : regs p125 RAX = W 0) by (reflexivity).
  cbn [interp readOp]. rewrite readReg64, Value128. cbn [writeRM]. rewrite pin_sp40.
  apply writeMem_wp.
  destruct (save b G (presized input pins) origin 4 p125 5 (W 0) L125
    ltac:(lia) eq_refl ltac:(intros; lia)) as [Owned128 L128].
  split; [exact Owned128|].
  pose (p128 := pinWrite p125 40 (W 0)).
  exact (Next p128 L128).
Qed.

Lemma record_store b G input pins origin d n Q :
  Live b G (presized input pins) origin 6 d ->
  (forall t, Live b G (recorded input pins) origin 6 t ->
    resume n Q (State t (pushPC b 168))) ->
  resume (5+n) Q (State d (pushPC b 133)).
Proof.
  intros Live0 Next.
  eapply (push_step b _ _ d _ _ _ _ (op_133 b));
    [exact (live_image _ _ _ _ _ _ Live0)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [ rewrite name_sp24; exact (live_saved _ _ _ _ _ _ Live0 3%nat ltac:(lia) ltac:(lia) ltac:(lia)) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p133 := setReg d RAX (W 0)).
  pose proof (live_same b G (presized input pins) origin 6 d p133 Live0
    ltac:(constructor; reflexivity) eq_refl) as L133.
  eapply (push_step b _ _ p133 _ _ _ _ (op_138 b));
    [exact (live_image _ _ _ _ _ _ L133)|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 4294967296)).
  split; [ exact (record_length b G input pins origin 6 p133 L133) |]. rewrite W_U. cbn [All].
  pose (p138 := setFlags p133 (subFlags (W 0) (W 4294967296) (sub (W 0) (W 4294967296)))).
  pose proof (live_same b G (presized input pins) origin 6 p133 p138 L133
    ltac:(constructor; reflexivity) eq_refl) as L138.
  eapply (push_step b _ _ p138 _ _ _ _ (op_146 b));
    [exact (live_image _ _ _ _ _ _ L138)|].
  cbn [interp]. change (test CAE (status p138)) with false. cbn [All].
  eapply (push_step b _ _ p138 _ _ _ _ (op_152 b));
    [exact (live_image _ _ _ _ _ _ L138)|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 33)).
  split; [ exact (record_pointer b G _ origin 6 p138 L138) |]. rewrite W_U, writeReg64. cbn [All].
  pose (p152 := setReg p138 RCX (headerBase G 33)).
  pose proof (live_same b G (presized input pins) origin 6 p138 p152 L138
    ltac:(constructor; reflexivity) eq_refl) as L152.
  eapply (push_step b _ _ p152 _ _ _ _ (op_160 b));
    [exact (live_image _ _ _ _ _ _ L152)|].
  cbn [interp readOp writeRM].
  rewrite (record_addr G p152 eq_refl eq_refl).
  apply writeMem_wp.
  assert (Bound160 : (0 < List.length (AguaL.words (presized input pins) (AguaL.tier0 33)))%nat).
  { pose proof (proj1 (proj2 (old_sizes input pins))). lia. }
  destruct (write b G (presized input pins) origin 6 p152 33 0 (W 0) L152
    ltac:(lia) ltac:(unfold Touched; lia) Bound160) as [Owned160 L160].
  split; [exact Owned160|].
  pose (p160 := heapWrite G p152 33 0 (W 0)).
  exact (Next p160 L160).
Qed.

End X64NanonPushHead.
