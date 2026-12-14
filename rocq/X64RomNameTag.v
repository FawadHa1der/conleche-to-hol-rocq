(** The tag reader uses the physical descriptor for array 244. MOVZX
    reads the selected byte from the current heap, then CMP/JNE tests
    the zero-extended word reloaded from the second stack slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CompilerBin
  X64CheckAPinBytes X64CheckAPinStart X64PinReads X64PresizeGroups
  X64RomNamesHead X64RomNameBytes X64RomNameHead
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiInitialHeap AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64CompilerBin
  X64CheckAPinBytes X64CheckAPinStart X64PinReads X64PresizeGroups
  X64RomNamesHead X64RomNameBytes X64RomNameHead
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiInitialHeap.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNameTag.
Local Opaque checkerTable load.

Lemma reader_base_address G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 24)) = Some (U (pinBase G)).
Proof.
  intros Table M Reg. destruct pins_location as [Dom [_ Base]]. rewrite <- Table in Dom, Base.
  change (load 8 (dmem d) (descriptor d 24) = Some (U (pinBase G))).
  rewrite (@descriptor_table_cell G d 24 Reg), <- Base.
  unfold pinBase, base8. apply (mem_base M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Lemma reader_tag_address G m d start tag :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  regs d RCX = pinBase G -> regs d RAX = start -> tagAt m start = Some tag ->
  load 1 (dmem d) (addr d (Addr RCX (Some (RAX,Sc1)) 0)) = Some (UB tag).
Proof.
  intros Table M Base Index Read.
  destruct pins_location as [Dom _]. rewrite <- Table in Dom.
  assert (At : addr d (Addr RCX (Some (RAX,Sc1)) 0) =
    offset (pinBase G) (Z.to_nat (U start))).
  { change (W (U (regs d RCX) + 0 + 1 * U (regs d RAX)) =
      W (U (pinBase G) + Z.of_nat (Z.to_nat (U start)))).
    rewrite Base, Index, Z.add_0_r, Z.mul_1_l, Z2Nat.id by (pose proof (U_range start); lia).
    reflexivity. }
  rewrite At. unfold pinBase. rewrite address_offset. apply load_single.
  exact (mem_get8 M pinsArray Dom _ Read).
Qed.

Definition afterTag b tag :=
  if UB tag =? 0 then romNameOffset b 64 else romNameOffset b 125.

Lemma tag_compared tag :
  let w := W (UB tag) in
  test CNE (subFlags w (W 0) (sub w (W 0))) = negb (UB tag =? 0).
Proof.
  intro w. rewrite cmp_not_equal. unfold eqb, w.
  change (U (W 0)) with 0. rewrite U_W, Z.mod_small; [reflexivity|].
  pose proof (UB_range tag). unfold wordModulus. lia.
Qed.

Lemma reader_tag_test b d tag n Q :
  RomNameImage b (dmem d) -> NameSlot d 1 (W (UB tag)) ->
  (forall f, romNameRun b n Q (State (setFlags d f) (afterTag b tag))) ->
  romNameRun b (2+n) Q (State d (romNameOffset b 56)).
Proof.
  intros Image Read Next.
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_56 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U (W (UB tag))).
  split; [rewrite name_sp8; exact Read|]. rewrite W_U. cbn [readOp All].
  pose (f := subFlags (W (UB tag)) (W 0) (sub (W (UB tag)) (W 0))).
  eapply (rom_name_step b _ _ (setFlags d f) _ _ _ (rom_name_op_62 b)); [exact Image|].
  cbn [interp setFlags status]. unfold f. rewrite tag_compared.
  specialize (Next (subFlags (W (UB tag)) (W 0) (sub (W (UB tag)) (W 0)))).
  unfold afterTag in Next. destruct (UB tag =? 0); exact Next.
Qed.

Record TagFrame b G m start ret tag origin d : Prop := {
  tf_frame : ReaderFrame b G m origin d;
  tf_cursor : NameSlot d 0 start;
  tf_tag : NameSlot d 1 (W (UB tag));
  tf_ret : NameSlot d 14 ret
}.

Lemma tag_unchanged b G m start ret tag origin d t :
  TagFrame b G m start ret tag origin d -> Unchanged d t ->
  TagFrame b G m start ret tag origin t.
Proof.
  intros [Frame Cursor Tag Ret] Same. constructor.
  - exact (reader_unchanged b G m origin d t Frame Same).
  - exact (reader_slot_unchanged d t 0 start Same Cursor).
  - exact (reader_slot_unchanged d t 1 (W (UB tag)) Same Tag).
  - exact (reader_slot_unchanged d t 14 ret Same Ret).
Qed.

Lemma reader_tag_spill b G m origin d start ret tag n Q :
  LayoutOk G -> RomNameOffStack b G -> ReaderFrame b G m origin d ->
  NameSlot d 0 start -> NameSlot d 14 ret -> regs d RAX = W (UB tag) ->
  (forall t, TagFrame b G m start ret tag origin t ->
    romNameRun b n Q (State t (afterTag b tag))) ->
  romNameRun b (3+n) Q (State d (romNameOffset b 51)).
Proof.
  intros Layout Apart Frame Cursor Ret Value Next.
  pose (v := W (UB tag)). pose (t := pinWrite d 8 v).
  destruct (reader_frame_store b G m origin d 8 v Layout Apart Frame ltac:(lia))
    as [Owned After].
  assert (Word : NameSlot t 1 v) by exact (name_slot_store d 1 v).
  assert (Spilled : TagFrame b G m start ret tag origin t).
  { constructor.
    - exact After.
    - exact (reader_slot_other d 1 0 v start ltac:(lia) ltac:(lia) ltac:(lia) Cursor).
    - exact Word.
    - exact (reader_slot_other d 1 14 v ret ltac:(lia) ltac:(lia) ltac:(lia) Ret). }
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_51 b));
    [exact (rf_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Value. cbn [writeRM]. rewrite name_sp8.
  apply writeMem_wp. split; [exact Owned|].
  apply (reader_tag_test b t tag n Q (rf_image _ _ _ _ _ After) Word).
  intro f. apply (Next (setFlags t f)).
  apply (tag_unchanged b G m start ret tag origin t _ Spilled). constructor; reflexivity.
Qed.

Lemma reader_tag_load b G m origin d start ret tag n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  ReaderFrame b G m origin d -> NameSlot d 0 start -> NameSlot d 14 ret ->
  regs d RAX = start -> tagAt m start = Some tag ->
  (forall t, TagFrame b G m start ret tag origin t ->
    romNameRun b n Q (State t (afterTag b tag))) ->
  romNameRun b (5+n) Q (State d (romNameOffset b 42)).
Proof.
  intros Layout Table Apart Frame Cursor Ret Index Tag Next.
  pose proof (rf_image _ _ _ _ _ Frame) as Image.
  pose proof (rf_memory _ _ _ _ _ Frame) as M.
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_42 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (pinBase G)).
  split; [exact (reader_base_address G m d Table M (rf_table _ _ _ _ _ Frame))|].
  rewrite W_U, writeReg64. cbn [All].
  pose (t := setReg d RCX (pinBase G)).
  eapply (rom_name_step b _ _ t _ _ _ (rom_name_op_46 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB tag).
  split; [exact (reader_tag_address G m t start tag Table M eq_refl Index Tag)|].
  pose (u := setReg t RAX (W (UB tag))).
  assert (Same : Unchanged d u) by (constructor; reflexivity).
  exact (reader_tag_spill b G m origin u start ret tag n Q Layout Apart
    (reader_unchanged b G m origin d u Frame Same)
    (reader_slot_unchanged d u 0 start Same Cursor)
    (reader_slot_unchanged d u 14 ret Same Ret) eq_refl Next).
Qed.

Theorem rom_name_tag b G m start ret s tag n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  (forall d, TagFrame b G m start ret tag (machine s) d ->
    romNameRun b n Q (State d (afterTag b tag))) ->
  romNameRun b (14+n) Q s.
Proof.
  intros Layout Table Apart Entry Tag Next.
  apply (rom_name_head b G m start ret s (5+n) Q Layout Table Apart Entry).
  intros d Frame Cursor Ret Index. unfold afterTagBound. rewrite Tag.
  exact (reader_tag_load b G m (machine s) d start ret tag n Q
    Layout Table Apart Frame Cursor Ret Index Tag Next).
Qed.

Theorem rom_name_oob b G m start ret s :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = None ->
  romNameRun b 9 (fun t => pc t = pinErrorPC b /\
    ReaderFrame b G m (machine s) (machine t) /\
    NameSlot (machine t) 0 start /\ NameSlot (machine t) 14 ret) s.
Proof.
  intros Layout Table Apart Entry Missing.
  apply (rom_name_head b G m start ret s 0 _ Layout Table Apart Entry).
  intros d Frame Cursor Ret Index. unfold afterTagBound. rewrite Missing.
  split; [reflexivity|]. split; [exact Frame|]. split; [exact Cursor|exact Ret].
Qed.

End X64RomNameTag.
Print Assumptions X64RomNameTag.rom_name_tag.
Print Assumptions X64RomNameTag.rom_name_oob.
