(** Machine state at the first probe of the anonymous-name table. Read
    the two header words through the scaled descriptor at R15+552 and
    the generation word through the table-relative control array.
    Both hash multiplies, the xor-shift, and the unsigned high multiply
    execute with all choices for the undefined flags. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonFindHead.

Definition NanonFindOffStack b G :=
  forall i, (i < 351)%nat -> ~ InStack G (Z.to_nat (U (nanonFindOffset b i))).

Lemma probe_slot G : layoutTable G = checkerTable -> PresizeSlot G 34 2016 552.
Proof. intro Table. constructor; rewrite Table; vm_compute; reflexivity. Qed.

Lemma control_slot :
  dom64 checkerTable (AguaL.tier0 1) = true /\
  tbl64 checkerTable (AguaL.tier0 1) = Some (Z.to_nat 43072).
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque checkerTable presized load.

Definition ZeroCell m a i :=
  nth_error (AguaL.words m (AguaL.tier0 a)) i = Some (W 0).
Record ProbeCells m : Prop := {
  cells_capacity : ZeroCell m 34 0;
  cells_offset : ZeroCell m 34 1;
  cells_generation : ZeroCell m 1 62;
  cells_first : ZeroCell m 34 16
}.

Lemma probe_checked m a i :
  Z.of_nat i < wordModulus ->
  AguaL.ld64 m (AguaL.tier0 a) (address i) = AguaL.Ok (W 0) ->
  ZeroCell m a i.
Proof.
  intros Small Read. unfold AguaL.ld64 in Read.
  rewrite address_value, AguaL.getZ_nat in Read by exact Small.
  unfold ZeroCell. destruct (nth_error (AguaL.words m (AguaL.tier0 a)) i);
    cbn [AguaL.checked] in Read; [now injection Read as ->|discriminate].
Qed.

Lemma probe_cells input pins : ProbeCells (presized input pins).
Proof.
  destruct (nanon_reads input pins) as [Cap [Start [Gen First]]].
  constructor; apply probe_checked; try (unfold wordModulus; lia); assumption.
Qed.

Lemma probe_read G m d a i :
  MemRel G m (dmem d) -> dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  ZeroCell m a i ->
  load 8 (dmem d) (offset (headerBase G a) (8*i)) = Some (U (W 0)).
Proof.
  intros M Dom Read. unfold headerBase. rewrite address_offset.
  exact (mem_get64 M (AguaL.tier0 a) Dom i Read).
Qed.

Lemma probe_descriptor G d off :
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 ->
  addr d (Addr R15 (Some (RSI,Sc8)) off) = tableCell G off.
Proof.
  intros Table Zero.
  change (W (U (regs d R15) + off + 8 * U (regs d RSI)) =
          W (Z.of_nat (tableAddress G) + off)).
  rewrite Table, Zero. change (U (W 0)) with 0.
  now rewrite Z.mul_0_r, Z.add_0_r.
Qed.

Lemma probe_base G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 552)) =
    Some (U (headerBase G 34)).
Proof.
  intros Table M Base Tier. destruct (probe_slot G Table) as [Dom _ Position].
  rewrite (probe_descriptor G d 552 Base Tier), <- Position.
  exact (mem_base M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma probe_generation G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> ProbeCells m ->
  load 8 (dmem d) (addr d (slot R15 43568)) = Some (U (W 0)).
Proof.
  intros Layout Table M Base Cells. destruct control_slot as [Dom Off].
  rewrite <- Table in Dom, Off.
  assert (At : addr d (slot R15 43568) = offset (headerBase G 1) (8*62)).
  { change (descriptor d 43568 = offset (headerBase G 1) (8*62)).
    rewrite (@descriptor_table_cell G d 43568 Base).
    unfold headerBase. rewrite address_offset, (@layout_relative G Layout _ _ Dom Off).
    unfold tableCell, address. rewrite !Nat2Z.inj_add, Z2Nat.id by lia.
    f_equal. lia. }
  rewrite At. exact (probe_read G m d 1 62 M Dom (cells_generation _ Cells)).
Qed.

Record FindFrame b G m origin d : Prop := {
  ff_memory : MemRel G m (dmem d);
  ff_bounds : FrameBounds G d 11;
  ff_space : Z.of_nat (stackLow G) + 88 <= U (regs origin RSP);
  ff_sp : regs d RSP = sub (regs origin RSP) (W 88);
  ff_table : U (regs d R15) = Z.of_nat (tableAddress G);
  ff_fuel : regs d R14 = regs origin R14;
  ff_vec : zmms d = zmms origin;
  ff_keep : NamesKept G origin d;
  ff_image : NanonFindImage b (dmem d)
}.

Lemma find_slot_ret origin d ret :
  regs d RSP = sub (regs origin RSP) (W 88) ->
  load 8 (dmem d) (regs origin RSP) = Some (U ret) -> NameSlot d 11 ret.
Proof.
  intros SP Read. unfold NameSlot. rewrite SP.
  change (load 8 (dmem d) (add (sub (regs origin RSP) (W 88)) (W 88)) = Some (U ret)).
  now rewrite sub_add_restore.
Qed.

(** Any write to a complete word of the eleven-slot frame preserves
    the physical heap, caller bytes, and every byte of this lookup. *)
Lemma find_frame_store b G m origin d i v :
  LayoutOk G -> NanonFindOffStack b G -> FindFrame b G m origin d ->
  (i+8 <= 88)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) i) = Some old) /\
  FindFrame b G m origin (pinWrite d i v).
Proof.
  intros Layout Apart [Memory Bounds Space SP Table Fuel Vec Keep Image] Fit.
  assert (Region : StackAddresses G (region (offset (regs d RSP) i) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 11 (i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 11 (i+j) Bounds ltac:(lia)). }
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
    + exact Space.
    + exact SP.
    + exact Table.
    + exact Fuel.
    + exact Vec.
    + intros q Safe. rewrite pin_write_outside; [exact (Keep q Safe)|].
      intro Hit. destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
      destruct Hit as [j [J Eq]]. subst q. rewrite SP, offset_add in Above.
      change (U (regs origin RSP) <=
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 11))) (i+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + intros k x Cell. rewrite pin_write_outside; [exact (Image k x Cell)|].
      intro Hit. apply (Apart k).
      * change (k < List.length (map B nanonFindBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (Region _ Hit).
Qed.

Lemma find_unchanged b G m origin d t :
  FindFrame b G m origin d -> Unchanged d t -> FindFrame b G m origin t.
Proof.
  intros [Memory Bounds Space SP Table Fuel Vec Keep Image] [M V P F T].
  constructor.
  - now rewrite M.
  - unfold FrameBounds, frameTop. rewrite P. exact Bounds.
  - exact Space.
  - now rewrite P.
  - now rewrite T.
  - now rewrite F.
  - now rewrite V.
  - unfold NamesKept. rewrite M. exact Keep.
  - now rewrite M.
Qed.

Definition findReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 88) (sub old (W 88)))) RSP (sub old (W 88)).

Lemma find_sp64 d : addr d (slot RSP 64) = offset (regs d RSP) 64.
Proof. exact (pin_sp_address d 64). Qed.

Lemma find_reserved_bounds G d :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 88 <= U (regs d RSP) ->
  FrameBounds G (findReserved d) 11.
Proof.
  intros Bounds Space.
  assert (New : U (regs (findReserved d) RSP) = U (regs d RSP) - 88).
  { change (U (sub (regs d RSP) (W 88)) = U (regs d RSP) - 88).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop.
  rewrite New. lia.
Qed.

Record FindTier b G m origin d : Prop := {
  ft_frame : FindFrame b G m origin d;
  ft_tier : regs d RSI = W 0;
  ft_index : regs d R12 = W 0;
  ft_hash : regs d R8 = nanonHash;
  ft_spill : NameSlot d 0 (W 0);
  ft_ret : NameSlot d 11 (afterNanonFind b)
}.

Lemma find_tier_store b G m origin d n Q :
  LayoutOk G -> NanonFindOffStack b G -> FindFrame b G m origin d ->
  regs d RDI = W 0 -> regs d RSI = W 0 -> regs d R8 = nanonHash ->
  NameSlot d 11 (afterNanonFind b) ->
  (forall t, FindTier b G m origin t ->
    nanonFindRun b n Q (State t (nanonFindOffset b 22))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b 11)).
Proof.
  intros Layout Apart Frame Tier Mask Hash Ret Next.
  destruct (find_frame_store b G m origin d 0 (W 0) Layout Apart Frame ltac:(lia))
    as [Owned Stored].
  pose (x := pinWrite d 0 (W 0)).
  assert (Return : NameSlot x 11 (afterNanonFind b)).
  { exact (reader_slot_other d 0 11 (W 0) (afterNanonFind b)
      ltac:(lia) ltac:(lia) ltac:(lia) Ret). }
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_11 b));
    [exact (ff_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Tier. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_15 b));
    [exact (ff_image _ _ _ _ _ Stored)|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (t := setReg x R12 (W 0)).
  assert (Same : Unchanged x t) by (constructor; reflexivity).
  apply (Next t). constructor.
  - exact (find_unchanged b G m origin x t Stored Same).
  - exact Mask.
  - reflexivity.
  - exact Hash.
  - exact (reader_slot_unchanged x t 0 (W 0) Same (name_slot_store d 0 (W 0))).
  - exact (reader_slot_unchanged x t 11 (afterNanonFind b) Same Return).
Qed.

Lemma find_tier_mask b d n Q :
  NanonFindImage b (dmem d) -> regs d RDI = W 0 ->
  (forall t, Unchanged d t -> regs t RDI = W 0 -> regs t RSI = W 0 ->
    regs t R8 = regs d R8 -> nanonFindRun b n Q (State t (nanonFindOffset b 11))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b 4)).
Proof.
  intros Image Tier Next.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_4 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Tier, writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ (setReg d RSI (W 0)) _ _ _ (nanon_find_op_7 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|exact Tier|reflexivity|reflexivity].
Qed.

Lemma find_enter b G m ret origin d n Q :
  LayoutOk G -> AtNanonFind b G m ret origin (State d (nanonFindPC b)) ->
  NanonFindImage b (dmem d) -> NanonFindOffStack b G ->
  (forall t, FindTier b G m d t -> nanonFindRun b n Q (State t (nanonFindOffset b 22))) ->
  nanonFindRun b (5+n) Q (State d (nanonFindPC b)).
Proof.
  intros Layout At Image Apart Next.
  assert (Space : Z.of_nat (stackLow G) + 88 <= U (regs d RSP)).
  { pose proof (find_space _ _ _ _ _ _ At) as Room. cbn [machine] in Room. lia. }
  pose (x := findReserved d).
  assert (F : FindFrame b G m d x).
  { constructor.
    - exact (find_memory _ _ _ _ _ _ At).
    - exact (find_reserved_bounds G d (find_bounds _ _ _ _ _ _ At) Space).
    - exact Space.
    - reflexivity.
    - exact (find_table _ _ _ _ _ _ At).
    - reflexivity.
    - reflexivity.
    - intros q Safe. reflexivity.
    - exact Image. }
  rewrite <- nanon_find_start.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (find_tier_mask b x (2+n)%nat Q Image (find_tier _ _ _ _ _ _ At)).
  intros y Same Tier Mask Hash.
  apply (find_tier_store b G m d y n Q Layout Apart (find_unchanged b G m d x y F Same)
    Tier Mask).
  - rewrite Hash. exact (find_hash _ _ _ _ _ _ At).
  - exact (reader_slot_unchanged x y 11 (afterNanonFind b) Same
      (find_slot_ret d x (afterNanonFind b) eq_refl (find_return _ _ _ _ _ _ At))).
  - exact Next.
Qed.

Lemma find_headers b G m origin d n Q :
  layoutTable G = checkerTable -> ProbeCells m -> FindTier b G m origin d ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R8 = regs d R8 -> regs t R10 = W 8 -> regs t RAX = W 2 ->
    nanonFindRun b n Q (State t (nanonFindOffset b 53))) ->
  nanonFindRun b (6+n) Q (State d (nanonFindOffset b 22)).
Proof.
  intros Table Cells [Frame Tier Index Hash Spill Ret] Next.
  pose proof (ff_memory _ _ _ _ _ Frame) as M.
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  pose proof (probe_base G m d Table M (ff_table _ _ _ _ _ Frame) Tier) as Base.
  destruct (probe_slot G Table) as [Dom Len Pos].
  pose proof (probe_read G m d 34 0 M Dom (cells_capacity _ Cells)) as Header.
  pose proof (probe_read G m d 34 1 M Dom (cells_offset _ Cells)) as Pointer.
  pose (bp := headerBase G 34).
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_22 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U bp).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  pose (a := setReg d R10 bp).
  eapply (nanon_find_step b _ _ a _ _ _ (nanon_find_op_30 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { change (load 8 (dmem d) (W (U bp + 0 + 0)) = Some (U (W 0))).
    rewrite Z.add_0_r. exact Header. }
  rewrite W_U, writeReg64. cbn [All].
  pose (c := setReg a R10 (W 0)).
  eapply (nanon_find_step b _ _ c _ _ _ (nanon_find_op_33 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (e := setReg (setFlags c (addFlags (W 8) (W 0) (W 8))) R10 (W 8)).
  eapply (nanon_find_step b _ _ e _ _ _ (nanon_find_op_37 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U bp).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  pose (f := setReg e R11 bp).
  eapply (nanon_find_step b _ _ f _ _ _ (nanon_find_op_45 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { change (load 8 (dmem d) (W (U bp + 8 + 0)) = Some (U (W 0))).
    rewrite Z.add_0_r. exact Pointer. }
  rewrite W_U, writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ (setReg f R11 (W 0)) _ _ _ (nanon_find_op_49 b));
    [exact Image|].
  cbn [interp All]. apply Next; [constructor; reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity|reflexivity].
Qed.

Record FindReady b G m origin d : Prop := {
  fr_frame : FindFrame b G m origin d;
  fr_tier : regs d RSI = W 0;
  fr_index : regs d R12 = W 0;
  fr_hash : regs d R8 = nanonHash;
  fr_capacity : regs d R10 = W 8;
  fr_generation : regs d R9 = W 0;
  fr_offset : NameSlot d 8 (W 2);
  fr_ret : NameSlot d 11 (afterNanonFind b)
}.

Lemma find_generation_load b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> ProbeCells m ->
  FindFrame b G m origin d -> NameSlot d 0 (W 0) ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R8 = regs d R8 -> regs t R10 = regs d R10 -> regs t R9 = W 0 ->
    nanonFindRun b n Q (State t (nanonFindOffset b 70))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b 58)).
Proof.
  intros Layout Table Cells Frame Spill Next.
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_58 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { exact (probe_generation G m d Layout Table (ff_memory _ _ _ _ _ Frame)
      (ff_table _ _ _ _ _ Frame) Cells). }
  rewrite W_U, writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ (setReg d R9 (W 0)) _ _ _ (nanon_find_op_65 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 0)). split; [rewrite name_sp0; exact Spill|].
  rewrite W_U. cbn [undefinedProduct All]. intros sf zf af pf.
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity].
Qed.

Lemma find_spill_offset b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> NanonFindOffStack b G ->
  ProbeCells m -> FindTier b G m origin d -> regs d R10 = W 8 -> regs d RAX = W 2 ->
  (forall t, FindReady b G m origin t -> nanonFindRun b n Q (State t (nanonFindOffset b 70))) ->
  nanonFindRun b (3+n) Q (State d (nanonFindOffset b 53)).
Proof.
  intros Layout Table Apart Cells [Frame Tier Index Hash Spill Ret] Capacity Start Next.
  destruct (find_frame_store b G m origin d 64 (W 2) Layout Apart Frame ltac:(lia))
    as [Owned After].
  pose (y := pinWrite d 64 (W 2)).
  assert (Saved : NameSlot y 0 (W 0)).
  { exact (reader_slot_other d 8 0 (W 2) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) Spill). }
  assert (Return : NameSlot y 11 (afterNanonFind b)).
  { exact (reader_slot_other d 8 11 (W 2) (afterNanonFind b)
      ltac:(lia) ltac:(lia) ltac:(lia) Ret). }
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_53 b));
    [exact (ff_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Start. cbn [writeRM]. rewrite find_sp64.
  apply writeMem_wp. split; [exact Owned|].
  apply (find_generation_load b G m origin y n Q Layout Table Cells After Saved).
  intros t Same SI Count H Size Gen. apply (Next t). constructor.
  - exact (find_unchanged b G m origin y t After Same).
  - rewrite SI. exact Tier.
  - rewrite Count. exact Index.
  - rewrite H. exact Hash.
  - rewrite Size. exact Capacity.
  - exact Gen.
  - exact (reader_slot_unchanged y t 8 (W 2) Same (name_slot_store d 8 (W 2))).
  - exact (reader_slot_unchanged y t 11 (afterNanonFind b) Same Return).
Qed.

Lemma find_prepare b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> NanonFindOffStack b G ->
  ProbeCells m -> FindTier b G m origin d ->
  (forall t, FindReady b G m origin t -> nanonFindRun b n Q (State t (nanonFindOffset b 70))) ->
  nanonFindRun b (9+n) Q (State d (nanonFindOffset b 22)).
Proof.
  intros Layout Table Apart Cells Tier Next.
  apply (find_headers b G m origin d (3+n)%nat Q Table Cells Tier).
  intros t Same SI Count H Size Start.
  apply (find_spill_offset b G m origin t n Q Layout Table Apart Cells);
    [|exact Size|exact Start|exact Next].
  destruct Tier as [F T C Hash Spill Ret]. constructor.
  - exact (find_unchanged b G m origin d t F Same).
  - now rewrite SI.
  - now rewrite Count.
  - now rewrite H.
  - exact (reader_slot_unchanged d t 0 (W 0) Same Spill).
  - exact (reader_slot_unchanged d t 11 (afterNanonFind b) Same Ret).
Qed.

Definition probeFactor := W 11400714819323198485.
Definition probeProduct := mul probeFactor nanonHash.
Definition probeUpper := W (Z.shiftr (U probeProduct) 32).
Definition probeMix := W (Z.lxor (U probeProduct) (U probeUpper)).
Lemma probe_high : W (Z.shiftr (U probeMix * U (W 8)) 64) = W 7.
Proof. vm_compute. reflexivity. Qed.

Definition findProduct d r f :=
  setFlags (setReg (setReg d r probeFactor) r probeProduct) f.

Lemma find_imul b d r i n Q :
  NanonFindEncoding b i 10 (Mov64 (Reg r) (Imm 11400714819323198485)) ->
  NanonFindEncoding b (i+10) 4 (IMul r (RM (Reg R8))) ->
  NanonFindImage b (dmem d) -> r <> R8 -> regs d R8 = nanonHash ->
  (forall f, nanonFindRun b n Q (State (findProduct d r f) (nanonFindOffset b (i+10+4)))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b i)).
Proof.
  intros Move Product Image Other Hash Next.
  eapply (nanon_find_step b _ _ d _ _ _ Move); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ (setReg d r probeFactor) _ _ _ Product); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  assert (Factor : regs (setReg d r probeFactor) r = probeFactor).
  { apply putReg_same. }
  assert (Input : regs (setReg d r probeFactor) R8 = nanonHash).
  { cbn [setReg regs]. now rewrite putReg_other by congruence. }
  rewrite Factor, Input. cbn [undefinedProduct All]. intros sf zf af pf. apply Next.
Qed.

Definition findMixed d f g :=
  setReg (setFlags (setReg (setFlags d f) R13 probeUpper) g) RAX probeMix.

Lemma find_mix b d n Q :
  NanonFindImage b (dmem d) -> regs d RAX = probeProduct -> regs d R13 = probeProduct ->
  (forall f g, nanonFindRun b n Q (State (findMixed d f g) (nanonFindOffset b 105))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b 98)).
Proof.
  intros Image AX Thirteen Next.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_98 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Thirteen.
  assert (Count : shiftCount d (CImm 32) = 32) by reflexivity.
  rewrite Count. change (32 =? 0) with false. change (32 =? 1) with false.
  cbn [All]. intros af ofl. rewrite writeReg64. cbn [All].
  pose (f := fromResult probeUpper (Z.testbit (U probeProduct) (32-1)) af ofl).
  pose (x := setReg (setFlags d f) R13 probeUpper).
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_102 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  assert (A : regs x RAX = probeProduct) by exact AX.
  assert (Y : regs x R13 = probeUpper) by reflexivity.
  rewrite A, Y. cbn [All]. intro aux. rewrite writeReg64. cbn [All].
  exact (Next f (fromResult probeMix false aux false)).
Qed.

Lemma find_finish_hash b d n Q :
  NanonFindImage b (dmem d) -> regs d RAX = probeMix -> regs d R10 = W 8 ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R9 = regs d R9 -> regs t R10 = regs d R10 ->
    regs t R13 = W 7 -> regs t RDI = W 0 ->
    nanonFindRun b n Q (State t (nanonFindOffset b 121))) ->
  nanonFindRun b (4+n) Q (State d (nanonFindOffset b 105)).
Proof.
  intros Image AX Capacity Next.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_105 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Capacity, writeReg64. cbn [All].
  pose (x := setReg d R13 (W 8)).
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_108 b)); [exact Image|].
  cbn [interp]. rewrite readReg64.
  assert (A : regs x RAX = probeMix) by exact AX.
  assert (Eight : regs x R13 = W 8) by reflexivity.
  rewrite A, Eight, probe_high. cbn [undefinedProduct All]. intros sf zf af pf.
  eapply (nanon_find_step b _ _ _ _ _ _ (nanon_find_op_111 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ _ _ _ _ (nanon_find_op_114 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity|reflexivity].
Qed.

Record FirstProbe b G m origin s : Prop := {
  fp_pc : pc s = nanonFindOffset b 121;
  fp_frame : FindFrame b G m origin (machine s);
  fp_tier : regs (machine s) RSI = W 0;
  fp_index : regs (machine s) R12 = W 0;
  fp_capacity : regs (machine s) R10 = W 8;
  fp_generation : regs (machine s) R9 = W 0;
  fp_home : regs (machine s) R13 = W 7;
  fp_key : regs (machine s) RDI = W 0;
  fp_offset : NameSlot (machine s) 8 (W 2);
  fp_ret : NameSlot (machine s) 11 (afterNanonFind b)
}.

Lemma find_hash_steps b G m origin d :
  FindReady b G m origin d ->
  nanonFindRun b 10 (FirstProbe b G m origin) (State d (nanonFindOffset b 70)).
Proof.
  intros [Frame Tier Index Hash Capacity Gen Start Ret].
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  apply (find_imul b d RAX 70 8 _ (nanon_find_op_70 b) (nanon_find_op_80 b)
    Image ltac:(discriminate) Hash).
  intro f. pose (x := findProduct d RAX f).
  apply (find_imul b x R13 84 6 _ (nanon_find_op_84 b) (nanon_find_op_94 b)
    Image ltac:(discriminate) Hash).
  intro g. pose (y := findProduct x R13 g).
  apply (find_mix b y 4 _ Image eq_refl eq_refl).
  intros h j. pose (z := findMixed y h j).
  apply (find_finish_hash b z 0 _ Image eq_refl Capacity).
  intros t Stable SI Count Generation Eight Home Key.
  assert (Same : Unchanged d t).
  { eapply (unchanged_trans d z t); [constructor; reflexivity|exact Stable]. }
  constructor; cbn [pc machine].
  - reflexivity.
  - exact (find_unchanged b G m origin d t Frame Same).
  - rewrite SI. exact Tier.
  - rewrite Count. exact Index.
  - rewrite Eight. exact Capacity.
  - rewrite Generation. exact Gen.
  - exact Home.
  - exact Key.
  - exact (reader_slot_unchanged d t 8 (W 2) Same Start).
  - exact (reader_slot_unchanged d t 11 (afterNanonFind b) Same Ret).
Qed.

Local Opaque nanonFindRun.
Theorem nanon_find_head b G input pins ret origin s :
  LayoutOk G -> layoutTable G = checkerTable ->
  AtNanonFind b G (presized input pins) ret origin s ->
  NanonFindImage b (dmem (machine s)) -> NanonFindOffStack b G ->
  nanonFindRun b 24 (FirstProbe b G (presized input pins) (machine s)) s.
Proof.
  intros Layout Table At Image Apart. destruct s as [d here].
  pose proof (find_pc _ _ _ _ _ _ At) as PC. cbn [pc] in PC. subst here.
  apply (find_enter b G (presized input pins) ret origin d 19 _ Layout At Image Apart).
  intros t Tier.
  apply (find_prepare b G (presized input pins) d t 10 _
    Layout Table Apart (probe_cells input pins) Tier).
  intros u Ready. exact (find_hash_steps b G (presized input pins) d u Ready).
Qed.

End X64NanonFindHead.
Print Assumptions X64NanonFindHead.probe_cells.
Print Assumptions X64NanonFindHead.nanon_find_head.
