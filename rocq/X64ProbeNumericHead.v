(** Build the first probe using the current-memory tier and header cells.
    Use the existing frame and data invariants at each paired step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckAPinStart
  X64PresizeFrame X64PresizeGroups X64PresizeReads X64RomNamesHead
  X64RomNameHead X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead
  X64ReaderNumericStep X64ProbeNumericBytes
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64SetupStoreBytes X64CheckAPinStart
  X64PresizeFrame X64PresizeGroups X64PresizeReads X64RomNamesHead
  X64RomNameHead X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead
  X64ReaderNumericStep X64ProbeNumericBytes.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ProbeNumericHead.
Local Opaque load checkerTable presized.

Lemma paired_find_tier_store b G m origin d n Q :
  LayoutOk G -> NanonFindOffStack b G -> FindFrame b G m origin d ->
  regs d RDI = W 0 -> regs d RSI = W 0 -> regs d R8 = nanonHash ->
  NameSlot d 11 (afterNanonFind b) ->
  (forall t, FindTier b G m origin t ->
    NanonFindPath b n Q (State t (nanonFindOffset b 22))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b 11)).
Proof.
  intros Layout Apart Frame Tier Mask Hash Ret Next.
  destruct (find_frame_store b G m origin d 0 (W 0) Layout Apart Frame ltac:(lia))
    as [Owned Stored].
  pose (x := pinWrite d 0 (W 0)).
  assert (Return : NameSlot x 11 (afterNanonFind b)).
  { exact (reader_slot_other d 0 11 (W 0) (afterNanonFind b)
      ltac:(lia) ltac:(lia) ltac:(lia) Ret). }
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_11 b));
    [exact (ff_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Tier. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_15 b));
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

Lemma paired_find_tier_mask b d n Q :
  NanonFindImage b (dmem d) -> regs d RDI = W 0 ->
  (forall t, Unchanged d t -> regs t RDI = W 0 -> regs t RSI = W 0 ->
    regs t R8 = regs d R8 -> NanonFindPath b n Q (State t (nanonFindOffset b 11))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b 4)).
Proof.
  intros Image Tier Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_4 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Tier, writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ (setReg d RSI (W 0)) _ _ _ (nanon_find_code_7 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|exact Tier|reflexivity|reflexivity].
Qed.

Lemma paired_find_enter b G m ret origin d n Q :
  LayoutOk G -> AtNanonFind b G m ret origin (State d (nanonFindPC b)) ->
  NanonFindImage b (dmem d) -> NanonFindOffStack b G ->
  (forall t, FindTier b G m d t -> NanonFindPath b n Q (State t (nanonFindOffset b 22))) ->
  NanonFindPath b (5+n) Q (State d (nanonFindPC b)).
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
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (paired_find_tier_mask b x (2+n)%nat Q Image (find_tier _ _ _ _ _ _ At)).
  intros y Same Tier Mask Hash.
  apply (paired_find_tier_store b G m d y n Q Layout Apart (find_unchanged b G m d x y F Same)
    Tier Mask).
  - rewrite Hash. exact (find_hash _ _ _ _ _ _ At).
  - exact (reader_slot_unchanged x y 11 (afterNanonFind b) Same
      (find_slot_ret d x (afterNanonFind b) eq_refl (find_return _ _ _ _ _ _ At))).
  - exact Next.
Qed.

Lemma paired_find_headers b G m origin d n Q :
  layoutTable G = checkerTable -> ProbeCells m -> FindTier b G m origin d ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R8 = regs d R8 -> regs t R10 = W 8 -> regs t RAX = W 2 ->
    NanonFindPath b n Q (State t (nanonFindOffset b 53))) ->
  NanonFindPath b (6+n) Q (State d (nanonFindOffset b 22)).
Proof.
  intros Table Cells [Frame Tier Index Hash Spill Ret] Next.
  pose proof (ff_memory _ _ _ _ _ Frame) as M.
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  pose proof (probe_base G m d Table M (ff_table _ _ _ _ _ Frame) Tier) as Base.
  destruct (probe_slot G Table) as [Dom Len Pos].
  pose proof (probe_read G m d 34 0 M Dom (cells_capacity _ Cells)) as Header.
  pose proof (probe_read G m d 34 1 M Dom (cells_offset _ Cells)) as Pointer.
  pose (bp := headerBase G 34).
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_22 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U bp).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  pose (a := setReg d R10 bp).
  eapply (paired_nanon_find_step b _ _ a _ _ _ (nanon_find_code_30 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { change (load 8 (dmem d) (W (U bp + 0 + 0)) = Some (U (W 0))).
    rewrite Z.add_0_r. exact Header. }
  rewrite W_U, writeReg64. cbn [All].
  pose (c := setReg a R10 (W 0)).
  eapply (paired_nanon_find_step b _ _ c _ _ _ (nanon_find_code_33 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (e := setReg (setFlags c (addFlags (W 8) (W 0) (W 8))) R10 (W 8)).
  eapply (paired_nanon_find_step b _ _ e _ _ _ (nanon_find_code_37 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U bp).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  pose (f := setReg e R11 bp).
  eapply (paired_nanon_find_step b _ _ f _ _ _ (nanon_find_code_45 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { change (load 8 (dmem d) (W (U bp + 8 + 0)) = Some (U (W 0))).
    rewrite Z.add_0_r. exact Pointer. }
  rewrite W_U, writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ (setReg f R11 (W 0)) _ _ _ (nanon_find_code_49 b));
    [exact Image|].
  cbn [interp All]. apply Next; [constructor; reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity|reflexivity].
Qed.

Lemma paired_find_generation_load b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> ProbeCells m ->
  FindFrame b G m origin d -> NameSlot d 0 (W 0) ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R8 = regs d R8 -> regs t R10 = regs d R10 -> regs t R9 = W 0 ->
    NanonFindPath b n Q (State t (nanonFindOffset b 70))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b 58)).
Proof.
  intros Layout Table Cells Frame Spill Next.
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_58 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split.
  { exact (probe_generation G m d Layout Table (ff_memory _ _ _ _ _ Frame)
      (ff_table _ _ _ _ _ Frame) Cells). }
  rewrite W_U, writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ (setReg d R9 (W 0)) _ _ _ (nanon_find_code_65 b));
    [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 0)). split; [rewrite name_sp0; exact Spill|].
  rewrite W_U. cbn [undefinedProduct All]. intros sf zf af pf.
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity].
Qed.

Lemma paired_find_spill_offset b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> NanonFindOffStack b G ->
  ProbeCells m -> FindTier b G m origin d -> regs d R10 = W 8 -> regs d RAX = W 2 ->
  (forall t, FindReady b G m origin t -> NanonFindPath b n Q (State t (nanonFindOffset b 70))) ->
  NanonFindPath b (3+n) Q (State d (nanonFindOffset b 53)).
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
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_53 b));
    [exact (ff_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite readReg64, Start. cbn [writeRM]. rewrite find_sp64.
  apply writeMem_wp. split; [exact Owned|].
  apply (paired_find_generation_load b G m origin y n Q Layout Table Cells After Saved).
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

Lemma paired_find_prepare b G m origin d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> NanonFindOffStack b G ->
  ProbeCells m -> FindTier b G m origin d ->
  (forall t, FindReady b G m origin t -> NanonFindPath b n Q (State t (nanonFindOffset b 70))) ->
  NanonFindPath b (9+n) Q (State d (nanonFindOffset b 22)).
Proof.
  intros Layout Table Apart Cells Tier Next.
  apply (paired_find_headers b G m origin d (3+n)%nat Q Table Cells Tier).
  intros t Same SI Count H Size Start.
  apply (paired_find_spill_offset b G m origin t n Q Layout Table Apart Cells);
    [|exact Size|exact Start|exact Next].
  destruct Tier as [F T C Hash Spill Ret]. constructor.
  - exact (find_unchanged b G m origin d t F Same).
  - now rewrite SI.
  - now rewrite Count.
  - now rewrite H.
  - exact (reader_slot_unchanged d t 0 (W 0) Same Spill).
  - exact (reader_slot_unchanged d t 11 (afterNanonFind b) Same Ret).
Qed.

Lemma paired_find_imul b d r i n Q :
  NanonFindCode b i 10 (Mov64 (Reg r) (Imm 11400714819323198485)) ->
  NanonFindCode b (i+10) 4 (IMul r (RM (Reg R8))) ->
  NanonFindImage b (dmem d) -> r <> R8 -> regs d R8 = nanonHash ->
  (forall f, NanonFindPath b n Q (State (findProduct d r f) (nanonFindOffset b (i+10+4)))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b i)).
Proof.
  intros Move Product Image Other Hash Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ Move); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ (setReg d r probeFactor) _ _ _ Product); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  assert (Factor : regs (setReg d r probeFactor) r = probeFactor).
  { apply putReg_same. }
  assert (Input : regs (setReg d r probeFactor) R8 = nanonHash).
  { cbn [setReg regs]. now rewrite putReg_other by congruence. }
  rewrite Factor, Input. cbn [undefinedProduct All]. intros sf zf af pf. apply Next.
Qed.

Lemma paired_find_mix b d n Q :
  NanonFindImage b (dmem d) -> regs d RAX = probeProduct -> regs d R13 = probeProduct ->
  (forall f g, NanonFindPath b n Q (State (findMixed d f g) (nanonFindOffset b 105))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b 98)).
Proof.
  intros Image AX Thirteen Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_98 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Thirteen.
  assert (Count : shiftCount d (CImm 32) = 32) by reflexivity.
  rewrite Count. change (32 =? 0) with false. change (32 =? 1) with false.
  cbn [All]. intros af ofl. rewrite writeReg64. cbn [All].
  pose (f := fromResult probeUpper (Z.testbit (U probeProduct) (32-1)) af ofl).
  pose (x := setReg (setFlags d f) R13 probeUpper).
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_102 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  assert (A : regs x RAX = probeProduct) by exact AX.
  assert (Y : regs x R13 = probeUpper) by reflexivity.
  rewrite A, Y. cbn [All]. intro aux. rewrite writeReg64. cbn [All].
  exact (Next f (fromResult probeMix false aux false)).
Qed.

Lemma paired_find_finish_hash b d n Q :
  NanonFindImage b (dmem d) -> regs d RAX = probeMix -> regs d R10 = W 8 ->
  (forall t, Unchanged d t -> regs t RSI = regs d RSI -> regs t R12 = regs d R12 ->
    regs t R9 = regs d R9 -> regs t R10 = regs d R10 ->
    regs t R13 = W 7 -> regs t RDI = W 0 ->
    NanonFindPath b n Q (State t (nanonFindOffset b 121))) ->
  NanonFindPath b (4+n) Q (State d (nanonFindOffset b 105)).
Proof.
  intros Image AX Capacity Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_105 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Capacity, writeReg64. cbn [All].
  pose (x := setReg d R13 (W 8)).
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_108 b)); [exact Image|].
  cbn [interp]. rewrite readReg64.
  assert (A : regs x RAX = probeMix) by exact AX.
  assert (Eight : regs x R13 = W 8) by reflexivity.
  rewrite A, Eight, probe_high. cbn [undefinedProduct All]. intros sf zf af pf.
  eapply (paired_nanon_find_step b _ _ _ _ _ _ (nanon_find_code_111 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ _ _ _ _ (nanon_find_code_114 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity|reflexivity].
Qed.

Lemma paired_find_hash_steps b G m origin d :
  FindReady b G m origin d ->
  NanonFindPath b 10 (FirstProbe b G m origin) (State d (nanonFindOffset b 70)).
Proof.
  intros [Frame Tier Index Hash Capacity Gen Start Ret].
  pose proof (ff_image _ _ _ _ _ Frame) as Image.
  apply (paired_find_imul b d RAX 70 8 _ (nanon_find_code_70 b) (nanon_find_code_80 b)
    Image ltac:(discriminate) Hash).
  intro f. pose (x := findProduct d RAX f).
  apply (paired_find_imul b x R13 84 6 _ (nanon_find_code_84 b) (nanon_find_code_94 b)
    Image ltac:(discriminate) Hash).
  intro g. pose (y := findProduct x R13 g).
  apply (paired_find_mix b y 4 _ Image eq_refl eq_refl).
  intros h j. pose (z := findMixed y h j).
  apply (paired_find_finish_hash b z 0 _ Image eq_refl Capacity).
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

Theorem paired_nanon_find_head b G input pins ret origin s :
  LayoutOk G -> layoutTable G = checkerTable ->
  AtNanonFind b G (presized input pins) ret origin s ->
  NanonFindImage b (dmem (machine s)) -> NanonFindOffStack b G ->
  NanonFindPath b 24 (FirstProbe b G (presized input pins) (machine s)) s.
Proof.
  intros Layout Table At Image Apart. destruct s as [d here].
  pose proof (find_pc _ _ _ _ _ _ At) as PC. cbn [pc] in PC. subst here.
  apply (paired_find_enter b G (presized input pins) ret origin d 19 _ Layout At Image Apart).
  intros t Tier.
  apply (paired_find_prepare b G (presized input pins) d t 10 _
    Layout Table Apart (probe_cells input pins) Tier).
  intros u Ready. exact (paired_find_hash_steps b G (presized input pins) d u Ready).
Qed.

End X64ProbeNumericHead.
