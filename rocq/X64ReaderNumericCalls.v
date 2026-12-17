(** First traversal and tag calls, including the two concrete R14 checks.
    Use the existing frame and data invariants at each paired step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckAPinStart
  X64PresizeFrame X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes
  AguaLHeapView AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush X64RomNamesHead X64FullFrame
  X64CallHoare X64CheckerCallBytes AguaLCompilerFuel X64RomNamesDispatch
  X64CheckAPinBytes X64PinReads X64PresizeGroups X64RomNameBytes AguaLTable
  AguaLTableFacts AguaLAbiInitialHeap X64RomNameHead X64RomNameTag
  X64RomNameDispatch X64ReaderNumericStep X64ReaderNumericBytes
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckAPinStart
  X64PresizeFrame X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes
  AguaLHeapView AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush X64RomNamesHead X64FullFrame
  X64CallHoare X64CheckerCallBytes AguaLCompilerFuel X64RomNamesDispatch
  X64CheckAPinBytes X64PinReads X64PresizeGroups X64RomNameBytes AguaLTable
  AguaLTableFacts AguaLAbiInitialHeap X64RomNameHead X64RomNameTag
  X64RomNameDispatch X64ReaderNumericStep X64ReaderNumericBytes.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericCalls.
Local Opaque load checkerTable.

Lemma paired_rom_names_stack b n Q d limit :
  RomNamesImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 48 <= U (regs d RSP) ->
  RomNamesPath b n Q (State (presizeReserved (namesTested d limit)) (romNamesOffset b 21)) ->
  RomNamesPath b (5+n) Q (State d (romNamesPC b)).
Proof.
  intros Image Read Room Next. rewrite <- rom_names_start.
  eapply (paired_rom_names_step b _ _ d _ _ _ (rom_names_code_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_rom_names_step b _ _ _ _ _ _ (rom_names_code_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (paired_rom_names_step b _ _ _ _ _ _ (rom_names_code_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (RomNamesPath b (2+n) Q (State (namesTested d limit) (romNamesOffset b 11))).
  eapply (paired_rom_names_step b _ _ _ _ _ _ (rom_names_code_11 b)); [exact Image|].
  cbn [interp]. rewrite (names_enough d limit Room). cbn [All].
  eapply (paired_rom_names_step b _ _ _ _ _ _ (rom_names_code_17 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma paired_rom_names_test b d count n Q :
  RomNamesImage b (dmem d) -> NameSlot d 1 count ->
  (forall f, RomNamesPath b n Q (State (setFlags d f) (afterCount b count))) ->
  RomNamesPath b (2+n) Q (State d (romNamesOffset b 35)).
Proof.
  intros Image Read Next.
  eapply (paired_rom_names_step b _ _ d _ _ _ (rom_names_code_35 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U count).
  split; [rewrite name_sp8; exact Read|]. rewrite W_U. cbn [readOp All].
  pose (f := subFlags count (W 0) (sub count (W 0))).
  eapply (paired_rom_names_step b _ _ (setFlags d f) _ _ _ (rom_names_code_41 b)); [exact Image|].
  cbn [interp setFlags status]. unfold f. rewrite cmp_not_equal.
  specialize (Next (subFlags count (W 0) (sub count (W 0)))).
  unfold afterCount in Next. destruct (eqb count (W 0)); exact Next.
Qed.

Lemma paired_rom_names_spill b G m origin d start count base ret n Q :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  regs d RDI = start -> regs d R8 = count -> regs d R9 = base ->
  NameSlot d 5 ret ->
  (forall t, NameFrame b G m origin t -> NameArgs t start count base ret ->
    RomNamesPath b n Q (State t (afterCount b count))) ->
  RomNamesPath b (5+n) Q (State d (romNamesOffset b 21)).
Proof.
  intros Layout Apart F0 Cursor Count Base Ret Next.
  destruct (name_frame_store b G m origin d 0 start Layout Apart F0 ltac:(lia)) as [O1 F1].
  pose (d1 := pinWrite d 0 start).
  destruct (name_frame_store b G m origin d1 8 count Layout Apart F1 ltac:(lia)) as [O2 F2].
  pose (d2 := pinWrite d1 8 count).
  destruct (name_frame_store b G m origin d2 16 base Layout Apart F2 ltac:(lia)) as [O3 F3].
  pose (d3 := pinWrite d2 16 base).
  assert (Start1 : NameSlot d1 0 start) by exact (name_slot_store d 0 start).
  assert (Start2 : NameSlot d2 0 start).
  { exact (name_slot_other d1 1 0 count start ltac:(lia) ltac:(lia) ltac:(lia) Start1). }
  assert (Start3 : NameSlot d3 0 start).
  { exact (name_slot_other d2 2 0 base start ltac:(lia) ltac:(lia) ltac:(lia) Start2). }
  assert (Count3 : NameSlot d3 1 count).
  { exact (name_slot_other d2 2 1 base count ltac:(lia) ltac:(lia) ltac:(lia)
      (name_slot_store d1 1 count)). }
  assert (Ret3 : NameSlot d3 5 ret).
  { apply (name_slot_other d2 2 5 base ret); try lia.
    apply (name_slot_other d1 1 5 count ret); try lia.
    exact (name_slot_other d 0 5 start ret ltac:(lia) ltac:(lia) ltac:(lia) Ret). }

  eapply (paired_rom_names_step b _ _ d _ _ _ (rom_names_code_21 b));
    [exact (nf_image _ _ _ _ _ F0)|].
  cbn [interp readOp]. rewrite readReg64, Cursor. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact O1|].
  eapply (paired_rom_names_step b _ _ d1 _ _ _ (rom_names_code_25 b));
    [exact (nf_image _ _ _ _ _ F1)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite name_sp8.
  assert (C : regs d1 R8 = count) by exact Count. rewrite C.
  apply writeMem_wp. split; [exact O2|].
  eapply (paired_rom_names_step b _ _ d2 _ _ _ (rom_names_code_30 b));
    [exact (nf_image _ _ _ _ _ F2)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  assert (B : regs d2 R9 = base) by exact Base. rewrite B.
  apply writeMem_wp. split; [exact O3|].
  apply (paired_rom_names_test b d3 count n Q (nf_image _ _ _ _ _ F3) Count3).
  intro f. apply (Next (setFlags d3 f)).
  - exact (name_frame_flags b G m origin d3 f F3).
  - apply (name_args_flags d3 start count base ret f).
    exact (Build_NameArgs d3 start count base ret Start3 Count3
      (name_slot_store d2 2 base) Ret3).
Qed.

Theorem paired_rom_names_head b G m start count base ret s n Q :
  LayoutOk G -> RomNamesOffStack b G -> RomNamesEntry b G m start count base ret s ->
  (forall d, NameFrame b G m (machine s) d -> NameArgs d start count base ret ->
    RomNamesPath b n Q (State d (afterCount b count))) ->
  RomNamesPath b (10+n) Q s.
Proof.
  intros Layout Apart [Target Memory Bounds Space Table Ret Cursor Count Base Image] Next.
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Memory, Bounds, Space, Table, Ret, Cursor, Count, Base, Image, Next.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (layout_stack_order Layout).
    pose proof (layout_stack_end Layout). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Table). exact (mem_limit Memory). }
  apply (paired_rom_names_stack b (5+n) Q d limit Image Read ltac:(lia)).
  pose (t := presizeReserved (namesTested d limit)).
  destruct (presize_locals_bounds G (namesTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : NameFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Table|reflexivity|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (paired_rom_names_spill b G m d t start count base ret n Q Layout Apart Frame
    Cursor Count Base (name_slot_ret d t ret eq_refl Ret) Next).
Qed.

Lemma paired_rom_name_fuel b d start n Q :
  RomNamesImage b (dmem d) -> NameSlot d 0 start ->
  RomNamesPath b n Q (State (readyReader d start) (readerBranch b d)) ->
  RomNamesPath b (3+n) Q (State d (romNamesOffset b 51)).
Proof.
  intros Image Read Next.
  eapply (paired_rom_names_step b _ _ d _ _ _ (rom_names_code_51 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
  split; [rewrite name_sp0; exact Read|]. rewrite W_U, writeReg64. cbn [All].
  eapply (paired_rom_names_step b _ _ (setReg d RDI start) _ _ _ (rom_names_code_55 b));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (RomNamesPath b (Datatypes.S n) Q
    (State (burned (setReg d RDI start)) (romNamesOffset b 59))).
  eapply (paired_rom_names_step b _ _ _ _ _ _ (rom_names_code_59 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  change (regs (setReg d RDI start) R14) with (regs d R14).
  unfold readerBranch in Next. destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma paired_rom_name_call b G m origin d start count base ret :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  NameArgs d start count base ret -> 0 < U (regs origin R14) ->
  RomNamesPath b 4 (AtRomName b G m start count base ret origin)
    (State d (romNamesOffset b 51)).
Proof.
  intros Layout Apart Frame Args Fuel.
  pose proof (nf_image _ _ _ _ _ Frame) as Image.
  apply (paired_rom_name_fuel b d start 1 _ Image (na_start _ _ _ _ _ Args)).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite (nf_fuel _ _ _ _ _ Frame). apply Z.eqb_neq. lia. }
  unfold readerBranch. rewrite NZ.
  pose (t := readyReader d start).
  eapply (paired_rom_names_step b _ _ t _ _ _ (rom_names_code_65 b)); [exact Image|].
  cbn [interp]. refine (call_write _ t (afterRomNameCall b) (romNamePC b) _ _).
  - exact (@call_owned G m t 5 Layout (nf_memory _ _ _ _ _ Frame)
      (nf_bounds _ _ _ _ _ Frame) (nf_room _ _ _ _ _ Frame)).
  - exact (name_reader_post b G m origin d start count base ret Layout Apart Frame Args Fuel).
Qed.

Lemma paired_rom_name_stack b n Q d limit :
  RomNameImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 120 <= U (regs d RSP) ->
  RomNamePath b n Q (State (readerReserved (readerTested d limit)) (romNameOffset b 21)) ->
  RomNamePath b (5+n) Q (State d (romNamePC b)).
Proof.
  intros Image Read Room Next. rewrite <- rom_name_start.
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_rom_name_step b _ _ _ _ _ _ (rom_name_code_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (paired_rom_name_step b _ _ _ _ _ _ (rom_name_code_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (RomNamePath b (2+n) Q (State (readerTested d limit) (romNameOffset b 11))).
  eapply (paired_rom_name_step b _ _ _ _ _ _ (rom_name_code_11 b)); [exact Image|].
  cbn [interp]. rewrite (reader_enough d limit Room). cbn [All].
  eapply (paired_rom_name_step b _ _ _ _ _ _ (rom_name_code_17 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma paired_reader_index b m d start length n Q :
  RomNameImage b (dmem d) -> NameSlot d 0 start ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U length) ->
  U length = Z.of_nat (List.length (AguaL.bytes m pinsArray)) ->
  (forall t, Unchanged d t -> regs t RAX = start ->
    RomNamePath b n Q (State t (afterTagBound b m start))) ->
  RomNamePath b (3+n) Q (State d (romNameOffset b 25)).
Proof.
  intros Image Cursor Length Size Next.
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_25 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
  split; [rewrite name_sp0; exact Cursor|]. rewrite W_U, writeReg64. cbn [All].
  eapply (paired_rom_name_step b _ _ (setReg d RAX start) _ _ _ (rom_name_code_29 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U length). split; [exact Length|].
  rewrite W_U. cbn [All].
  pose (f := subFlags start length (sub start length)).
  pose (t := setFlags (setReg d RAX start) f).
  eapply (paired_rom_name_step b _ _ t _ _ _ (rom_name_code_36 b)); [exact Image|].
  cbn [interp].
  assert (Branch : (if test CAE (status t) then pinErrorPC b else romNameOffset b 42) =
    afterTagBound b m start).
  { exact (reader_bound_target b m start length Size). }
  assert (Run : RomNamePath b n Q (State t (afterTagBound b m start))).
  { apply Next; [constructor; reflexivity|reflexivity]. }
  rewrite <- Branch in Run. destruct (test CAE (status t)); exact Run.
Qed.

Lemma paired_reader_spill b G m origin d start ret n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  ReaderFrame b G m origin d -> regs d RDI = start -> NameSlot d 14 ret ->
  (forall t, ReaderFrame b G m origin t -> NameSlot t 0 start -> NameSlot t 14 ret ->
    regs t RAX = start -> RomNamePath b n Q (State t (afterTagBound b m start))) ->
  RomNamePath b (4+n) Q (State d (romNameOffset b 21)).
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
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_21 b));
    [exact (rf_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Cursor. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  apply (paired_reader_index b m t start _ n Q (rf_image _ _ _ _ _ After) Start Length Size).
  intros u Same Index.
  exact (Next u (reader_unchanged b G m origin t u After Same)
    (reader_slot_unchanged t u 0 start Same Start)
    (reader_slot_unchanged t u 14 ret Same Return) Index).
Qed.

Theorem paired_rom_name_head b G m start ret s n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s ->
  (forall d, ReaderFrame b G m (machine s) d -> NameSlot d 0 start ->
    NameSlot d 14 ret -> regs d RAX = start ->
    RomNamePath b n Q (State d (afterTagBound b m start))) ->
  RomNamePath b (9+n) Q s.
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
  apply (paired_rom_name_stack b (4+n) Q d limit Image Read ltac:(lia)).
  pose (t := readerReserved (readerTested d limit)).
  destruct (reader_locals_bounds G (readerTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : ReaderFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Base|reflexivity|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (paired_reader_spill b G m d t start ret n Q Layout Table Apart Frame
    Cursor (reader_slot_ret d t ret eq_refl Ret) Next).
Qed.

Lemma paired_reader_tag_test b d tag n Q :
  RomNameImage b (dmem d) -> NameSlot d 1 (W (UB tag)) ->
  (forall f, RomNamePath b n Q (State (setFlags d f) (afterTag b tag))) ->
  RomNamePath b (2+n) Q (State d (romNameOffset b 56)).
Proof.
  intros Image Read Next.
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_56 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U (W (UB tag))).
  split; [rewrite name_sp8; exact Read|]. rewrite W_U. cbn [readOp All].
  pose (f := subFlags (W (UB tag)) (W 0) (sub (W (UB tag)) (W 0))).
  eapply (paired_rom_name_step b _ _ (setFlags d f) _ _ _ (rom_name_code_62 b)); [exact Image|].
  cbn [interp setFlags status]. unfold f. rewrite tag_compared.
  specialize (Next (subFlags (W (UB tag)) (W 0) (sub (W (UB tag)) (W 0)))).
  unfold afterTag in Next. destruct (UB tag =? 0); exact Next.
Qed.

Lemma paired_reader_tag_spill b G m origin d start ret tag n Q :
  LayoutOk G -> RomNameOffStack b G -> ReaderFrame b G m origin d ->
  NameSlot d 0 start -> NameSlot d 14 ret -> regs d RAX = W (UB tag) ->
  (forall t, TagFrame b G m start ret tag origin t ->
    RomNamePath b n Q (State t (afterTag b tag))) ->
  RomNamePath b (3+n) Q (State d (romNameOffset b 51)).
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
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_51 b));
    [exact (rf_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Value. cbn [writeRM]. rewrite name_sp8.
  apply writeMem_wp. split; [exact Owned|].
  apply (paired_reader_tag_test b t tag n Q (rf_image _ _ _ _ _ After) Word).
  intro f. apply (Next (setFlags t f)).
  apply (tag_unchanged b G m start ret tag origin t _ Spilled). constructor; reflexivity.
Qed.

Lemma paired_reader_tag_load b G m origin d start ret tag n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  ReaderFrame b G m origin d -> NameSlot d 0 start -> NameSlot d 14 ret ->
  regs d RAX = start -> tagAt m start = Some tag ->
  (forall t, TagFrame b G m start ret tag origin t ->
    RomNamePath b n Q (State t (afterTag b tag))) ->
  RomNamePath b (5+n) Q (State d (romNameOffset b 42)).
Proof.
  intros Layout Table Apart Frame Cursor Ret Index Tag Next.
  pose proof (rf_image _ _ _ _ _ Frame) as Image.
  pose proof (rf_memory _ _ _ _ _ Frame) as M.
  eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_42 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (pinBase G)).
  split; [exact (reader_base_address G m d Table M (rf_table _ _ _ _ _ Frame))|].
  rewrite W_U, writeReg64. cbn [All].
  pose (t := setReg d RCX (pinBase G)).
  eapply (paired_rom_name_step b _ _ t _ _ _ (rom_name_code_46 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB tag).
  split; [exact (reader_tag_address G m t start tag Table M eq_refl Index Tag)|].
  pose (u := setReg t RAX (W (UB tag))).
  assert (Same : Unchanged d u) by (constructor; reflexivity).
  exact (paired_reader_tag_spill b G m origin u start ret tag n Q Layout Apart
    (reader_unchanged b G m origin d u Frame Same)
    (reader_slot_unchanged d u 0 start Same Cursor)
    (reader_slot_unchanged d u 14 ret Same Ret) eq_refl Next).
Qed.

Theorem paired_rom_name_tag b G m start ret s tag n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  (forall d, TagFrame b G m start ret tag (machine s) d ->
    RomNamePath b n Q (State d (afterTag b tag))) ->
  RomNamePath b (14+n) Q s.
Proof.
  intros Layout Table Apart Entry Tag Next.
  apply (paired_rom_name_head b G m start ret s (5+n) Q Layout Table Apart Entry).
  intros d Frame Cursor Ret Index. unfold afterTagBound. rewrite Tag.
  exact (paired_reader_tag_load b G m (machine s) d start ret tag n Q
    Layout Table Apart Frame Cursor Ret Index Tag Next).
Qed.

Lemma paired_tag_burn b tag :
  RomNameCode b (tagBurnAt tag) 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  unfold tagBurnAt. destruct (UB tag =? 0); [apply rom_name_code_64|apply rom_name_code_133].
Qed.

Lemma paired_tag_below b tag :
  RomNameCode b (tagBurnAt tag + 4) 6 (JumpIf CB "ca_exhausted").
Proof.
  unfold tagBurnAt. destruct (UB tag =? 0); [exact (rom_name_code_68 b)|exact (rom_name_code_137 b)].
Qed.

Lemma paired_tag_call b tag :
  RomNameCode b (tagBurnAt tag + 4 + 6) 5 (Call (tagCallee tag)).
Proof.
  unfold tagBurnAt, tagCallee. destruct (UB tag =? 0);
    [exact (rom_name_code_74 b)|exact (rom_name_code_143 b)].
Qed.

Lemma paired_tag_prepare b G m start ret tag origin d n Q :
  TagFrame b G m start ret tag origin d ->
  (forall t, TagFrame b G m start ret tag origin t -> TagArgument start tag t ->
    RomNamePath b n Q (State t (romNameOffset b (tagBurnAt tag)))) ->
  RomNamePath b (tagSetup tag+n) Q (State d (afterTag b tag)).
Proof.
  intros Frame Next.
  pose proof (tf_frame _ _ _ _ _ _ _ _ Frame) as F.
  pose proof (rf_image _ _ _ _ _ F) as Image.
  unfold tagSetup, afterTag. unfold tagBurnAt in Next.
  destruct (UB tag =? 0) eqn:Test.
  - apply (Next d Frame). unfold TagArgument. intro Nonzero.
    apply Z.eqb_eq in Test. contradiction.
  - eapply (paired_rom_name_step b _ _ d _ _ _ (rom_name_code_125 b)); [exact Image|].
    cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
    split; [rewrite name_sp0; exact (tf_cursor _ _ _ _ _ _ _ _ Frame)|].
    rewrite W_U, writeReg64. cbn [All].
    eapply (paired_rom_name_step b _ _ (setReg d RDI start) _ _ _ (rom_name_code_129 b));
      [exact Image|].
    cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
    apply (Next (advanceCursor d start)).
    + apply (tag_unchanged b G m start ret tag origin d _ Frame). constructor; reflexivity.
    + intro Nonzero. change (add (W 1) start = add start (W 1)). apply add_comm.
Qed.

Lemma paired_tag_ready b G m start ret tag s n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  (forall d, TagFrame b G m start ret tag (machine s) d -> TagArgument start tag d ->
    RomNamePath b n Q (State d (romNameOffset b (tagBurnAt tag)))) ->
  RomNamePath b (14+(tagSetup tag+n)) Q s.
Proof.
  intros Layout Table Apart Entry Tag Next.
  apply (paired_rom_name_tag b G m start ret s tag (tagSetup tag+n)%nat Q Layout Table Apart Entry Tag).
  intros d Frame.
  exact (paired_tag_prepare b G m start ret tag (machine s) d n Q Frame Next).
Qed.

Lemma paired_tag_consume b d tag n Q :
  RomNameImage b (dmem d) ->
  RomNamePath b n Q (State (burned d)
    (if U (regs d R14) =? 0 then exhaustedPC b else romNameOffset b (tagBurnAt tag + 4 + 6))) ->
  RomNamePath b (2+n) Q (State d (romNameOffset b (tagBurnAt tag))).
Proof.
  intros Image Next.
  eapply (paired_rom_name_step b _ _ d _ _ _ (paired_tag_burn b tag)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (RomNamePath b (Datatypes.S n) Q
    (State (burned d) (romNameOffset b (tagBurnAt tag + 4)))).
  eapply (paired_rom_name_step b _ _ _ _ _ _ (paired_tag_below b tag)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma paired_tag_call_step b d tag (Q : state -> Prop) :
  RomNameImage b (dmem d) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d (tagReturn b tag)) (tagTarget b tag)) ->
  RomNamePath b 1 Q (State d (romNameOffset b (tagBurnAt tag + 4 + 6))).
Proof.
  intros Image Owned Next.
  eapply (paired_rom_name_step b _ _ d _ _ _ (paired_tag_call b tag)); [exact Image|].
  cbn [interp]. rewrite tag_target, tag_return.
  exact (call_write Q d (tagReturn b tag) (tagTarget b tag) Owned Next).
Qed.

Theorem paired_rom_name_valid b G m start ret s tag :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  0 < U (regs (machine s) R14) ->
  RomNamePath b (tagSteps tag) (AtTagCall b G m start ret tag (machine s)) s.
Proof.
  intros Layout Table Apart Entry Tag Positive. unfold tagSteps.
  apply (paired_tag_ready b G m start ret tag s 3 _ Layout Table Apart Entry Tag).
  intros d StateFrame Arg.
  pose proof (tf_frame _ _ _ _ _ _ _ _ StateFrame) as Frame.
  pose proof (rf_image _ _ _ _ _ Frame) as Image.
  apply (paired_tag_consume b d tag 1 _ Image).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite (rf_fuel _ _ _ _ _ Frame). apply Z.eqb_neq. lia. }
  rewrite NZ. apply (paired_tag_call_step b (burned d) tag _ Image).
  - exact (@call_owned G m (burned d) 14 Layout (rf_memory _ _ _ _ _ Frame)
      (rf_bounds _ _ _ _ _ Frame) (rf_room _ _ _ _ _ Frame)).
  - exact (tag_push b G m start ret tag (machine s) d Layout Apart StateFrame Arg Positive).
Qed.

Theorem paired_names_first b G m s :
  LayoutOk G -> RomNamesOffStack b G -> AtRomNames b G m s ->
  RomNamesEntry b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) s ->
  RomNamesPath b 14 (AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine s)) s.
Proof.
  intros Layout Apart At Entry.
  apply (paired_rom_names_head b G m (W 0) (W 51) (W 1) (afterRomNamesCall b)
    s 4 _ Layout Apart Entry).
  intros d Frame Args.
  unfold afterCount. change (eqb (W 51) (W 0)) with false.
  exact (paired_rom_name_call b G m (machine s) d (W 0) (W 51) (W 1)
    (afterRomNamesCall b) Layout Apart Frame Args ltac:(rewrite (names_fuel _ _ _ _ At); lia)).
Qed.

End X64ReaderNumericCalls.
