(** Recover the suspended interner after the actual persistent insertion.
    The stronger NamesKept predicate is unsuitable here because the push
    wrote four off-stack words. Kept still covers the complete caller stack
    and every code byte outside the touched arrays. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonPersistentCall X64NanonPushFrame X64NanonPushReturn
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush AguaL AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonPersistentCall X64NanonPushFrame X64NanonPushReturn
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonEpilogueFrame.
Local Opaque load checkerTable presized nanonPushed.

Definition InternPlaced b G :=
  forall i, (i < 305)%nat -> Outside G (internNanonOffset b i).

Lemma stack_apart G q :
  LayoutOk G -> layoutTable G = checkerTable ->
  InStack G (Z.to_nat (U q)) -> ApartArrays G q.
Proof.
  intros Layout Table Stack a Target Hit.
  apply (@layout_stack_array G Layout _ Stack).
  exists (pos64 (layoutTable G) (AguaL.tier0 a)).
  split; [|exact Hit].
  exact (proj2 (@table_pos64_bounds _ _ (touched_dom G a Table Target))).
Qed.

(** A RET advances the stack pointer one word. This proof uses the
    caller's frame bounds, including the eight bytes of its return PC. *)
Lemma restored_slot G caller d F i value :
  LayoutOk G -> layoutTable G = checkerTable -> FrameBounds G d F ->
  Kept G caller d ->
  regs d RSP = add (regs caller RSP) (W 8) ->
  U (regs caller RSP) <= U (regs d RSP) ->
  (i <= F)%nat -> NameSlot caller (Datatypes.S i) value -> NameSlot d i value.
Proof.
  intros Layout Table Bounds Keep SP Above I Slot.
  assert (At : offset (regs d RSP) (8*i) =
               offset (regs caller RSP) (8*Datatypes.S i)).
  { rewrite SP.
    change (offset (offset (regs caller RSP) 8) (8*i) =
            offset (regs caller RSP) (8*Datatypes.S i)).
    rewrite offset_add. f_equal. lia. }
  unfold NameSlot in Slot |- *. rewrite <- At in Slot. rewrite <- Slot.
  apply load_ext. intros j J. rewrite offset_add.
  assert (Address : U (offset (regs d RSP) (8*i+j)) =
                    U (regs d RSP) + Z.of_nat (8*i+j)).
  { unfold offset. rewrite U_W. apply Z.mod_small.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds. lia. }
  apply Keep.
  - right. lia.
  - apply (stack_apart G _ Layout Table). unfold InStack.
    unfold FrameBounds, frameTop in Bounds. pose proof (U_range (regs d RSP)). lia.
Qed.

Record Epilogue b G input pins origin d : Prop := {
  ep_mem : MemRel G (nanonPushed input pins) (dmem d);
  ep_bounds : FrameBounds G d 6;
  ep_space : Z.of_nat (stackLow G) + 272 <= U (regs origin RSP);
  ep_sp : regs d RSP = sub (regs origin RSP) (W 48);
  ep_table : U (regs d R15) = Z.of_nat (tableAddress G);
  ep_fuel : U (regs d R14) = 4611686018427366516;
  ep_vec : zmms d = zmms origin;
  ep_keep : Kept G origin d;
  ep_image : InternNanonImage b (dmem d);
  ep_ret : NameSlot d 6 (afterAnonCall b);
  ep_zero : regs d RAX = W 0
}.

Theorem recover b G input pins origin z t :
  LayoutOk G -> layoutTable G = checkerTable -> InternPlaced b G ->
  AtNanonPush b G (presized input pins) (afterAnonCall b) origin z ->
  Pushed b G input pins (machine z) t ->
  Epilogue b G input pins origin (machine t).
Proof.
  intros Layout Table Place Entry [PC M SP Base Fuel Vec Keep Zero].
  destruct (push_before _ _ _ _ _ _ Entry) as [d [Locals Call]].
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nn_space _ _ _ _ _ Frame) as Space.
  pose proof (push_distance _ _ _ _ _ _ Entry) as Distance.
  assert (Restored : regs (machine t) RSP = sub (regs origin RSP) (W 48)).
  { rewrite SP, (push_sp _ _ _ _ _ _ Entry). apply sub_add_restore. }
  assert (Bounds : FrameBounds G (machine t) 6).
  { unfold FrameBounds, frameTop. rewrite Restored, <- (nn_sp _ _ _ _ _ Frame).
    exact (nn_bounds _ _ _ _ _ Frame). }
  constructor.
  - exact M.
  - exact Bounds.
  - exact Space.
  - exact Restored.
  - exact Base.
  - rewrite Fuel. exact (push_fuel _ _ _ _ _ _ Entry).
  - rewrite Vec. exact (push_vec _ _ _ _ _ _ Entry).
  - intros q Safe Arrays.
    assert (Allowed : ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine z) RSP) <= U q).
    { destruct Safe as [Off|Above]; [left; exact Off|right; lia]. }
    exact (eq_trans (Keep q Allowed Arrays) (push_keep _ _ _ _ _ _ Entry q Safe)).
  - intros i v Byte.
    assert (I : (i < 305)%nat).
    { change (i < List.length (map B internNanonBytes))%nat.
      apply nth_error_Some. rewrite Byte. discriminate. }
    destruct (Place i I) as [Off Arrays].
    exact (eq_trans (Keep _ (or_introl Off) Arrays)
      (push_image _ _ _ _ _ _ Entry i v Byte)).
  - eapply (restored_slot G (machine z) (machine t) 6 6 (afterAnonCall b)
      Layout Table Bounds Keep SP).
    + rewrite Restored, subtract_small by lia. lia.
    + lia.
    + exact (push_saved_return _ _ _ _ _ _ Entry).
  - exact Zero.
Qed.

(** The spill at +274 is the only memory mutation in the epilogue.
    The code and the caller's return word remain readable after it. *)
Lemma spill_result b G input pins origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  Epilogue b G input pins origin d ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 24) = Some old) /\
  Epilogue b G input pins origin (pinWrite d 24 (W 0)) /\
  NameSlot (pinWrite d 24 (W 0)) 3 (W 0) /\
  (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (pinWrite d 24 (W 0)) q = dmem d q).
Proof.
  intros Layout Apart [Memory Bounds Space SP Table Fuel Vec Keep Image Ret Zero].
  assert (Region : StackAddresses G (region (offset (regs d RSP) 24) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 6 (24+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 6 (24+j) Bounds ltac:(lia)). }
  assert (Unchanged : forall q, ~ InStack G (Z.to_nat (U q)) ->
      dmem (pinWrite d 24 (W 0)) q = dmem d q).
  { intros q Off. apply pin_write_outside. intro Hit. exact (Off (Region q Hit)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 24) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - split; [|exact (conj (name_slot_store d 3 (W 0)) Unchanged)].
    constructor.
    + unfold pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 24) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + exact Bounds.
    + exact Space.
    + exact SP.
    + exact Table.
    + exact Fuel.
    + exact Vec.
    + intros q Safe Arrays. rewrite pin_write_outside; [exact (Keep q Safe Arrays)|].
      intro Hit. destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
      destruct Hit as [j [J Eq]]. subst q. rewrite SP, offset_add in Above.
      change (U (regs origin RSP) <=
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 6))) (24+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + intros i v Byte. rewrite Unchanged; [exact (Image i v Byte)|].
      apply Apart. change (i < List.length (map B internNanonBytes))%nat.
      apply nth_error_Some. rewrite Byte. discriminate.
    + exact (reader_slot_other d 3 6 (W 0) (afterAnonCall b)
        ltac:(lia) ltac:(lia) ltac:(lia) Ret).
    + exact Zero.
Qed.

End X64NanonEpilogueFrame.
