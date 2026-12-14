(** ca_f_rom_name through the checked tag index. A 112-byte reservation
    provides fourteen words below the incoming return address. The tag
    index comes from the actual first spill, compared against the current
    tier-244 length in the source heap's descriptor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckAPinBytes X64CheckAPinStart X64PinReads X64PresizeFrame X64PresizeGroups
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush AguaLAbiInitialHeap AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckAPinBytes X64CheckAPinStart X64PinReads X64PresizeFrame X64PresizeGroups
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush AguaLAbiInitialHeap.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNameHead.
Local Opaque checkerTable.

Definition RomNameOffStack b G :=
  forall i, (i < 148)%nat -> ~ InStack G (Z.to_nat (U (romNameOffset b i))).

Record RomNameEntry b G m start ret s : Prop := {
  re_pc : pc s = romNamePC b;
  re_memory : MemRel G m (dmem (machine s));
  re_bounds : FrameBounds G (machine s) 0;
  re_space : Z.of_nat (stackLow G) + 120 <= U (regs (machine s) RSP);
  re_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  re_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  re_cursor : regs (machine s) RDI = start;
  re_image : RomNameImage b (dmem (machine s))
}.

Lemma first_rom_name_entry b G m start count base ret origin s :
  AtRomName b G m start count base ret origin s ->
  Z.of_nat (stackLow G) + 120 <= U (regs (machine s) RSP) ->
  RomNameImage b (dmem (machine s)) ->
  RomNameEntry b G m start (afterRomNameCall b) s.
Proof.
  intros [At Memory Bounds SP Distance Table Fuel Cursor Ret C N B Caller Vec Keep Code]
    Space Image. constructor; assumption.
Qed.

Definition tagAt m start := nth_error (AguaL.bytes m pinsArray) (Z.to_nat (U start)).
Definition afterTagBound b m start :=
  match tagAt m start with
  | Some _ => romNameOffset b 42
  | None => pinErrorPC b
  end.

Record ReaderFrame b G m origin d : Prop := {
  rf_memory : MemRel G m (dmem d);
  rf_bounds : FrameBounds G d 14;
  rf_room : CallRoom G d;
  rf_space : Z.of_nat (stackLow G) + 120 <= U (regs origin RSP);
  rf_sp : regs d RSP = sub (regs origin RSP) (W 112);
  rf_table : U (regs d R15) = Z.of_nat (tableAddress G);
  rf_fuel : regs d R14 = regs origin R14;
  rf_vec : zmms d = zmms origin;
  rf_keep : NamesKept G origin d;
  rf_image : RomNameImage b (dmem d)
}.

Lemma reader_slot_other d i j w v : (i < 14)%nat -> (j <= 14)%nat -> i <> j ->
  NameSlot d j v -> NameSlot (pinWrite d (8*i) w) j v.
Proof.
  intros I J Diff Read. unfold NameSlot in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) i j w)
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma reader_slot_ret origin d ret :
  regs d RSP = sub (regs origin RSP) (W 112) ->
  load 8 (dmem d) (regs origin RSP) = Some (U ret) -> NameSlot d 14 ret.
Proof.
  intros SP Read. unfold NameSlot. rewrite SP.
  change (load 8 (dmem d) (add (sub (regs origin RSP) (W 112)) (W 112)) = Some (U ret)).
  now rewrite sub_add_restore.
Qed.

(** Any write to a complete word of the fourteen-slot frame preserves
    the physical heap, caller bytes, and every byte of this reader block. *)
Lemma reader_frame_store b G m origin d i v :
  LayoutOk G -> RomNameOffStack b G -> ReaderFrame b G m origin d ->
  (i+8 <= 112)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) i) = Some old) /\
  ReaderFrame b G m origin (pinWrite d i v).
Proof.
  intros Layout Apart [Memory Bounds Room Space SP Table Fuel Vec Keep Image] Fit.
  assert (Region : StackAddresses G (region (offset (regs d RSP) i) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 14 (i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 14 (i+j) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) i) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - constructor.
    + unfold pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) i) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + exact Bounds.
    + exact Room.
    + exact Space.
    + exact SP.
    + exact Table.
    + exact Fuel.
    + exact Vec.
    + intros q Safe. rewrite pin_write_outside; [exact (Keep q Safe)|].
      intro Hit. destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
      destruct Hit as [j [J Eq]]. subst q. rewrite SP, offset_add in Above.
      change (U (regs origin RSP) <=
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 14))) (i+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + intros k x Cell. rewrite pin_write_outside; [exact (Image k x Cell)|].
      intro Hit. apply (Apart k).
      * change (k < List.length (map B romNameBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (Region _ Hit).
Qed.

Local Opaque load.

Lemma reader_unchanged b G m origin d t :
  ReaderFrame b G m origin d -> Unchanged d t -> ReaderFrame b G m origin t.
Proof.
  intros [Memory Bounds Room Space SP Table Fuel Vec Keep Image] [M V P F T].
  constructor.
  - now rewrite M.
  - unfold FrameBounds, frameTop. rewrite P. exact Bounds.
  - unfold CallRoom. rewrite P. exact Room.
  - exact Space.
  - now rewrite P.
  - now rewrite T.
  - now rewrite F.
  - now rewrite V.
  - unfold NamesKept. rewrite M. exact Keep.
  - now rewrite M.
Qed.

Lemma reader_slot_unchanged d t i v :
  Unchanged d t -> NameSlot d i v -> NameSlot t i v.
Proof.
  intros [M V P F T] Read. unfold NameSlot. rewrite M, P. exact Read.
Qed.

Definition readerTested d limit :=
  let dist := sub (regs d RSP) limit in
  setFlags (setReg (setReg d RAX (regs d RSP)) RAX dist)
    (subFlags dist (W 120) (sub dist (W 120))).
Definition readerReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 112) (sub old (W 112)))) RSP (sub old (W 112)).

Lemma reader_enough d limit : U limit + 120 <= U (regs d RSP) ->
  test CB (status (readerTested d limit)) = false.
Proof.
  intro Room. unfold readerTested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (120 <= U (sub (regs d RSP) limit)).
  rewrite sub_unsigned. pose proof (U_range limit). pose proof (U_range (regs d RSP)).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma reader_locals_bounds G d :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 120 <= U (regs d RSP) ->
  FrameBounds G (readerReserved d) 14 /\ CallRoom G (readerReserved d).
Proof.
  intros Bounds Space.
  assert (New : U (regs (readerReserved d) RSP) = U (regs d RSP) - 112).
  { change (U (sub (regs d RSP) (W 112)) = U (regs d RSP) - 112).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop, CallRoom.
  rewrite New. lia.
Qed.

Lemma rom_name_stack b n Q d limit :
  RomNameImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 120 <= U (regs d RSP) ->
  romNameRun b n Q (State (readerReserved (readerTested d limit)) (romNameOffset b 21)) ->
  romNameRun b (5+n) Q (State d (romNamePC b)).
Proof.
  intros Image Read Room Next. rewrite <- rom_name_start.
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (rom_name_step b _ _ _ _ _ _ (rom_name_op_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (rom_name_step b _ _ _ _ _ _ (rom_name_op_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (romNameRun b (2+n) Q (State (readerTested d limit) (romNameOffset b 11))).
  eapply (rom_name_step b _ _ _ _ _ _ (rom_name_op_11 b)); [exact Image|].
  cbn [interp]. rewrite (reader_enough d limit Room). cbn [All].
  eapply (rom_name_step b _ _ _ _ _ _ (rom_name_op_17 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma reader_length G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 1488)) =
    Some (U (address (List.length (AguaL.bytes m pinsArray)))) /\
  U (address (List.length (AguaL.bytes m pinsArray))) =
    Z.of_nat (List.length (AguaL.bytes m pinsArray)).
Proof.
  intros Layout Table M Reg.
  destruct pins_location as [Dom [Len Base]]. rewrite <- Table in Dom, Len.
  pose proof (@table_pos8_bounds _ _ Dom) as Pos.
  pose proof (mem_size8 M pinsArray Dom) as Size. rewrite Size. split.
  - change (load 8 (dmem d) (descriptor d 1488) =
      Some (U (address (arraySize G (pos8 (layoutTable G) pinsArray))))).
    rewrite (@descriptor_table_cell G d 1488 Reg), <- Len.
    apply (mem_length M). lia.
  - apply address_value. pose proof (@layout_byte_end G _ Layout Pos). lia.
Qed.

Lemma reader_bound_target b m start length :
  U length = Z.of_nat (List.length (AguaL.bytes m pinsArray)) ->
  (if test CAE (subFlags start length (sub start length))
   then pinErrorPC b else romNameOffset b 42) = afterTagBound b m start.
Proof.
  intro Size. rewrite cmp_unsigned_above_equal, Size.
  unfold afterTagBound, tagAt. pose proof (U_range start).
  destruct (nth_error (AguaL.bytes m pinsArray) (Z.to_nat (U start))) as [v|] eqn:Read.
  - assert (Small : (Z.to_nat (U start) < List.length (AguaL.bytes m pinsArray))%nat).
    { apply nth_error_Some. rewrite Read. discriminate. }
    rewrite (proj2 (Z.ltb_lt (U start) (Z.of_nat (List.length (AguaL.bytes m pinsArray)))) ltac:(lia)). reflexivity.
  - apply nth_error_None in Read. rewrite (proj2 (Z.ltb_ge (U start) (Z.of_nat (List.length (AguaL.bytes m pinsArray)))) ltac:(lia)). reflexivity.
Qed.

Lemma reader_index b m d start length n Q :
  RomNameImage b (dmem d) -> NameSlot d 0 start ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U length) ->
  U length = Z.of_nat (List.length (AguaL.bytes m pinsArray)) ->
  (forall t, Unchanged d t -> regs t RAX = start ->
    romNameRun b n Q (State t (afterTagBound b m start))) ->
  romNameRun b (3+n) Q (State d (romNameOffset b 25)).
Proof.
  intros Image Cursor Length Size Next.
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_25 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
  split; [rewrite name_sp0; exact Cursor|]. rewrite W_U, writeReg64. cbn [All].
  eapply (rom_name_step b _ _ (setReg d RAX start) _ _ _ (rom_name_op_29 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U length). split; [exact Length|].
  rewrite W_U. cbn [All].
  pose (f := subFlags start length (sub start length)).
  pose (t := setFlags (setReg d RAX start) f).
  eapply (rom_name_step b _ _ t _ _ _ (rom_name_op_36 b)); [exact Image|].
  cbn [interp].
  assert (Branch : (if test CAE (status t) then pinErrorPC b else romNameOffset b 42) =
    afterTagBound b m start).
  { exact (reader_bound_target b m start length Size). }
  assert (Run : romNameRun b n Q (State t (afterTagBound b m start))).
  { apply Next; [constructor; reflexivity|reflexivity]. }
  rewrite <- Branch in Run. destruct (test CAE (status t)); exact Run.
Qed.

Lemma reader_spill b G m origin d start ret n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  ReaderFrame b G m origin d -> regs d RDI = start -> NameSlot d 14 ret ->
  (forall t, ReaderFrame b G m origin t -> NameSlot t 0 start -> NameSlot t 14 ret ->
    regs t RAX = start -> romNameRun b n Q (State t (afterTagBound b m start))) ->
  romNameRun b (4+n) Q (State d (romNameOffset b 21)).
Proof.
  intros Layout Table Apart Frame Cursor Ret Next.
  destruct (reader_frame_store b G m origin d 0 start Layout Apart Frame ltac:(lia))
    as [Owned After].
  pose (t := pinWrite d 0 start).
  destruct (reader_length G m t Layout Table (rf_memory _ _ _ _ _ After)
    (rf_table _ _ _ _ _ After)) as [Length Size].
  assert (Start : NameSlot t 0 start) by exact (name_slot_store d 0 start).
  assert (Return : NameSlot t 14 ret).
  { exact (reader_slot_other d 0 14 start ret ltac:(lia) ltac:(lia) ltac:(lia) Ret). }
  eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_21 b));
    [exact (rf_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Cursor. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  apply (reader_index b m t start _ n Q (rf_image _ _ _ _ _ After) Start Length Size).
  intros u Same Index.
  exact (Next u (reader_unchanged b G m origin t u After Same)
    (reader_slot_unchanged t u 0 start Same Start)
    (reader_slot_unchanged t u 14 ret Same Return) Index).
Qed.

Local Opaque romNameRun.
Theorem rom_name_head b G m start ret s n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s ->
  (forall d, ReaderFrame b G m (machine s) d -> NameSlot d 0 start ->
    NameSlot d 14 ret -> regs d RAX = start ->
    romNameRun b n Q (State d (afterTagBound b m start))) ->
  romNameRun b (9+n) Q s.
Proof.
  intros Layout Table Apart [Target Memory Bounds Space Base Ret Cursor Image] Next.
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Memory, Bounds, Space, Base, Ret, Cursor, Image, Next.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (layout_stack_order Layout).
    pose proof (layout_stack_end Layout). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Base). exact (mem_limit Memory). }
  apply (rom_name_stack b (4+n) Q d limit Image Read ltac:(lia)).
  pose (t := readerReserved (readerTested d limit)).
  destruct (reader_locals_bounds G (readerTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : ReaderFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Base|reflexivity|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (reader_spill b G m d t start ret n Q Layout Table Apart Frame
    Cursor (reader_slot_ret d t ret eq_refl Ret) Next).
Qed.

End X64RomNameHead.
Print Assumptions X64RomNameHead.rom_name_head.
Print Assumptions X64RomNameHead.first_rom_name_entry.
