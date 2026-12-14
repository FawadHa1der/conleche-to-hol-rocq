(** The first ten actual instructions of ca_f_rom_names_to. The three
    parameter slots and caller return word are tracked separately. The
    branch at +41 uses the count reloaded after the final store. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes AguaLHeapView AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckAPinStart
  X64PresizeFrame X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes
  AguaLHeapView AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNamesHead.

Definition RomNamesOffStack b G :=
  forall i, (i < 166)%nat -> ~ InStack G (Z.to_nat (U (romNamesOffset b i))).

Record RomNamesEntry b G m start count base ret s : Prop := {
  rn_pc : pc s = romNamesPC b;
  rn_memory : MemRel G m (dmem (machine s));
  rn_bounds : FrameBounds G (machine s) 0;
  rn_space : Z.of_nat (stackLow G) + 48 <= U (regs (machine s) RSP);
  rn_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  rn_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  rn_cursor : regs (machine s) RDI = start;
  rn_count : regs (machine s) R8 = count;
  rn_base : regs (machine s) R9 = base;
  rn_image : RomNamesImage b (dmem (machine s))
}.

Lemma first_rom_names_entry b G m s :
  AtRomNames b G m s -> RomNamesImage b (dmem (machine s)) ->
  RomNamesEntry b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) s.
Proof.
  intros [At Memory Bounds Distance Table Fuel Ret Cursor Count Base Code] Image.
  constructor; try assumption. lia.
Qed.

Definition NameSlot d (i : nat) v :=
  load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some (U v).
Definition NamesKept G origin d :=
  forall q, ~ InStack G (Z.to_nat (U q)) \/ U (regs origin RSP) <= U q ->
    dmem d q = dmem origin q.

Record NameFrame b G m origin d : Prop := {
  nf_memory : MemRel G m (dmem d);
  nf_bounds : FrameBounds G d 5;
  nf_room : CallRoom G d;
  nf_space : Z.of_nat (stackLow G) + 48 <= U (regs origin RSP);
  nf_sp : regs d RSP = sub (regs origin RSP) (W 40);
  nf_table : U (regs d R15) = Z.of_nat (tableAddress G);
  nf_fuel : regs d R14 = regs origin R14;
  nf_vec : zmms d = zmms origin;
  nf_keep : NamesKept G origin d;
  nf_image : RomNamesImage b (dmem d)
}.

Lemma name_sp0 d : addr d (slot RSP 0) = offset (regs d RSP) 0.
Proof. exact (pin_sp_address d 0). Qed.
Lemma name_sp8 d : addr d (slot RSP 8) = offset (regs d RSP) 8.
Proof. exact (pin_sp_address d 8). Qed.
Lemma name_sp24 d : addr d (slot RSP 24) = offset (regs d RSP) 24.
Proof. exact (pin_sp_address d 24). Qed.

Lemma name_slot_store d i v : NameSlot (pinWrite d (8*i) v) i v.
Proof. exact (@load_store_word (dmem d) (offset (regs d RSP) (8*i)) v). Qed.

Lemma name_slot_other d i j w v : (i < 5)%nat -> (j <= 5)%nat -> i <> j ->
  NameSlot d j v -> NameSlot (pinWrite d (8*i) w) j v.
Proof.
  intros I J Diff Read. unfold NameSlot in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) i j w)
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma name_slot_ret origin d ret :
  regs d RSP = sub (regs origin RSP) (W 40) ->
  load 8 (dmem d) (regs origin RSP) = Some (U ret) -> NameSlot d 5 ret.
Proof.
  intros SP Read. unfold NameSlot. rewrite SP.
  change (load 8 (dmem d) (add (sub (regs origin RSP) (W 40)) (W 40)) = Some (U ret)).
  now rewrite sub_add_restore.
Qed.

(** Any write to a complete word of the five-slot frame preserves
    the physical heap, caller bytes, and every byte of this loop. *)
Lemma name_frame_store b G m origin d i v :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  (i+8 <= 40)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) i) = Some old) /\
  NameFrame b G m origin (pinWrite d i v).
Proof.
  intros Layout Apart [Memory Bounds Room Space SP Table Fuel Vec Keep Image] Fit.
  assert (Region : StackAddresses G (region (offset (regs d RSP) i) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 5 (i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 5 (i+j) Bounds ltac:(lia)). }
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
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 5))) (i+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + intros k x Cell. rewrite pin_write_outside; [exact (Image k x Cell)|].
      intro Hit. apply (Apart k).
      * change (k < List.length (map B romNamesBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (Region _ Hit).
Qed.

Lemma name_frame_flags b G m origin d f :
  NameFrame b G m origin d -> NameFrame b G m origin (setFlags d f).
Proof.
  intros [M B R S P T F V K I]. constructor.
  - exact M.
  - exact B.
  - exact R.
  - exact S.
  - exact P.
  - exact T.
  - exact F.
  - exact V.
  - exact K.
  - exact I.
Qed.

Lemma rom_names_stack b n Q d limit :
  RomNamesImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 48 <= U (regs d RSP) ->
  romNamesRun b n Q (State (presizeReserved (namesTested d limit)) (romNamesOffset b 21)) ->
  romNamesRun b (5+n) Q (State d (romNamesPC b)).
Proof.
  intros Image Read Room Next. rewrite <- rom_names_start.
  eapply (rom_names_step b _ _ d _ _ _ (rom_names_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (rom_names_step b _ _ _ _ _ _ (rom_names_op_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (rom_names_step b _ _ _ _ _ _ (rom_names_op_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (romNamesRun b (2+n) Q (State (namesTested d limit) (romNamesOffset b 11))).
  eapply (rom_names_step b _ _ _ _ _ _ (rom_names_op_11 b)); [exact Image|].
  cbn [interp]. rewrite (names_enough d limit Room). cbn [All].
  eapply (rom_names_step b _ _ _ _ _ _ (rom_names_op_17 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Definition afterCount b count :=
  if eqb count (W 0) then romNamesOffset b 43 else romNamesOffset b 51.

Lemma rom_names_test b d count n Q :
  RomNamesImage b (dmem d) -> NameSlot d 1 count ->
  (forall f, romNamesRun b n Q (State (setFlags d f) (afterCount b count))) ->
  romNamesRun b (2+n) Q (State d (romNamesOffset b 35)).
Proof.
  intros Image Read Next.
  eapply (rom_names_step b _ _ d _ _ _ (rom_names_op_35 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U count).
  split; [rewrite name_sp8; exact Read|]. rewrite W_U. cbn [readOp All].
  pose (f := subFlags count (W 0) (sub count (W 0))).
  eapply (rom_names_step b _ _ (setFlags d f) _ _ _ (rom_names_op_41 b)); [exact Image|].
  cbn [interp setFlags status]. unfold f. rewrite cmp_not_equal.
  specialize (Next (subFlags count (W 0) (sub count (W 0)))).
  unfold afterCount in Next. destruct (eqb count (W 0)); exact Next.
Qed.

Record NameArgs d start count base ret : Prop := {
  na_start : NameSlot d 0 start;
  na_count : NameSlot d 1 count;
  na_base : NameSlot d 2 base;
  na_ret : NameSlot d 5 ret
}.

Local Opaque load.
Lemma name_args_flags d start count base ret f :
  NameArgs d start count base ret -> NameArgs (setFlags d f) start count base ret.
Proof.
  intros [Cursor Count Base Ret]. constructor.
  - exact Cursor.
  - exact Count.
  - exact Base.
  - exact Ret.
Qed.

Lemma rom_names_spill b G m origin d start count base ret n Q :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  regs d RDI = start -> regs d R8 = count -> regs d R9 = base ->
  NameSlot d 5 ret ->
  (forall t, NameFrame b G m origin t -> NameArgs t start count base ret ->
    romNamesRun b n Q (State t (afterCount b count))) ->
  romNamesRun b (5+n) Q (State d (romNamesOffset b 21)).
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

  eapply (rom_names_step b _ _ d _ _ _ (rom_names_op_21 b));
    [exact (nf_image _ _ _ _ _ F0)|].
  cbn [interp readOp]. rewrite readReg64, Cursor. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact O1|].
  eapply (rom_names_step b _ _ d1 _ _ _ (rom_names_op_25 b));
    [exact (nf_image _ _ _ _ _ F1)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite name_sp8.
  assert (C : regs d1 R8 = count) by exact Count. rewrite C.
  apply writeMem_wp. split; [exact O2|].
  eapply (rom_names_step b _ _ d2 _ _ _ (rom_names_op_30 b));
    [exact (nf_image _ _ _ _ _ F2)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  assert (B : regs d2 R9 = base) by exact Base. rewrite B.
  apply writeMem_wp. split; [exact O3|].
  apply (rom_names_test b d3 count n Q (nf_image _ _ _ _ _ F3) Count3).
  intro f. apply (Next (setFlags d3 f)).
  - exact (name_frame_flags b G m origin d3 f F3).
  - apply (name_args_flags d3 start count base ret f).
    exact (Build_NameArgs d3 start count base ret Start3 Count3
      (name_slot_store d2 2 base) Ret3).
Qed.

Local Opaque romNamesRun.
Theorem rom_names_head b G m start count base ret s n Q :
  LayoutOk G -> RomNamesOffStack b G -> RomNamesEntry b G m start count base ret s ->
  (forall d, NameFrame b G m (machine s) d -> NameArgs d start count base ret ->
    romNamesRun b n Q (State d (afterCount b count))) ->
  romNamesRun b (10+n) Q s.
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
  apply (rom_names_stack b (5+n) Q d limit Image Read ltac:(lia)).
  pose (t := presizeReserved (namesTested d limit)).
  destruct (presize_locals_bounds G (namesTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : NameFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Table|reflexivity|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (rom_names_spill b G m d t start count base ret n Q Layout Apart Frame
    Cursor Count Base (name_slot_ret d t ret eq_refl Ret) Next).
Qed.

End X64RomNamesHead.
Print Assumptions X64RomNamesHead.rom_names_head.
Print Assumptions X64RomNamesHead.first_rom_names_entry.
