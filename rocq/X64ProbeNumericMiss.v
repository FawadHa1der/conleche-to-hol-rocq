(** Execute the first probe, all four result moves, and the physical RET.
    Use the existing frame and data invariants at each paired step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeGroups X64PresizeReads X64RomNamesHead X64RomNameHead
  X64InternNanonBytes X64InternNanonHead X64NanonFindBytes X64NanonFindHead
  AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStackFrames AguaLCheckLoadedPresize
  X64NanonFindMiss X64ReaderNumericStep X64ProbeNumericBytes
  X64ProbeNumericHead
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeGroups X64PresizeReads X64RomNamesHead X64RomNameHead
  X64InternNanonBytes X64InternNanonHead X64NanonFindBytes X64NanonFindHead
  AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStackFrames AguaLCheckLoadedPresize
  X64NanonFindMiss X64ReaderNumericStep X64ProbeNumericBytes
  X64ProbeNumericHead.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ProbeNumericMiss.
Local Opaque load checkerTable presized.

Lemma paired_find_probe_address b d n Q :
  NanonFindImage b (dmem d) -> regs d R12 = W 0 -> regs d R10 = W 8 ->
  regs d R13 = W 7 -> NameSlot d 8 (W 2) ->
  (forall t, Unchanged d t -> regs t R11 = W 16 -> regs t R12 = regs d R12 ->
    regs t R13 = regs d R13 -> regs t RSI = regs d RSI -> regs t R9 = regs d R9 ->
    NanonFindPath b n Q (State t (nanonFindOffset b 141))) ->
  NanonFindPath b (5+n) Q (State d (nanonFindOffset b 121)).
Proof.
  intros Image Index Capacity Home Start Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_121 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp]. rewrite readReg64, Capacity.
  cbn [All].
  pose (x := setFlags d (subFlags (W 0) (W 8) (sub (W 0) (W 8)))).
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_124 b)); [exact Image|].
  cbn [interp]. change (test CAE (status x)) with false. cbn [All].
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_130 b)); [exact Image|].
  assert (Seven : regs x R13 = W 7) by exact Home.
  cbn [interp readOp]. rewrite readReg64, Seven, writeReg64. cbn [All].
  pose (y := setReg x R11 (W 7)).
  eapply (paired_nanon_find_step b _ _ y _ _ _ (nanon_find_code_133 b)); [exact Image|].
  cbn [interp]. rewrite readReg64.
  assert (Count : shiftCount y (CImm 1) = 1) by reflexivity.
  rewrite Count. change (1 =? 0) with false. change (1 =? 1) with true.
  cbn [All]. intro af. rewrite writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ _ _ _ _ (nanon_find_code_136 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 2)).
  split; [rewrite find_sp64; exact Start|].
  rewrite W_U, readReg64, writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity].
Qed.

Lemma paired_find_probe_guard b G m d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 -> ProbeCells m ->
  NanonFindImage b (dmem d) -> regs d R11 = W 16 ->
  (forall f, NanonFindPath b n Q (State (setFlags d f) (nanonFindOffset b 155))) ->
  NanonFindPath b (2+n) Q (State d (nanonFindOffset b 141)).
Proof.
  intros Layout Table M T Tier Cells Image Index Next.
  destruct (probe_size G m d Layout Table M T Tier Cells) as [Read Size].
  pose (length := AguaL.len64 m (AguaL.tier0 34)).
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_141 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp readRM].
  apply readMem_wp. exists (U length). split; [exact Read|].
  rewrite W_U. cbn [All].
  pose (f := subFlags (W 16) length (sub (W 16) length)).
  assert (Safe : test CAE (status (setFlags d f)) = false).
  { unfold f. cbn [setFlags status]. rewrite cmp_unsigned_above_equal.
    change (U (W 16)) with 16. rewrite (proj2 (Z.ltb_lt 16 (U length)) Size). reflexivity. }
  eapply (paired_nanon_find_step b _ _ (setFlags d f) _ _ _ (nanon_find_code_149 b)); [exact Image|].
  cbn [interp]. rewrite Safe. exact (Next f).
Qed.

Lemma paired_find_probe_miss b G m d n Q :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 -> ProbeCells m ->
  NanonFindImage b (dmem d) -> regs d R11 = W 16 -> regs d R9 = W 0 ->
  (forall t, Unchanged d t -> regs t R12 = regs d R12 -> regs t R13 = regs d R13 ->
    NanonFindPath b n Q (State t (nanonFindOffset b 172))) ->
  NanonFindPath b (4+n) Q (State d (nanonFindOffset b 155)).
Proof.
  intros Table M T Tier Cells Image Index Gen Next.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_155 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [exact (probe_base G m d Table M T Tier)|].
  rewrite W_U, writeReg64. cbn [All].
  pose (x := setReg d RBX (headerBase G 34)).
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_163 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [exact (probe_at_home G m x Table M Cells eq_refl Index)|].
  rewrite W_U, writeReg64. cbn [All].
  pose (y := setReg x RBX (W 0)).
  eapply (paired_nanon_find_step b _ _ y _ _ _ (nanon_find_code_167 b)); [exact Image|].
  assert (Zero : regs y R9 = W 0) by exact Gen.
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64, Zero. cbn [All].
  pose (z := setFlags y (subFlags (W 0) (W 0) (sub (W 0) (W 0)))).
  eapply (paired_nanon_find_step b _ _ z _ _ _ (nanon_find_code_170 b)); [exact Image|].
  cbn [interp]. change (test CA (status z)) with false. cbn [All].
  apply (Next z); [constructor; reflexivity|reflexivity|reflexivity].
Qed.

Lemma paired_find_epilogue b G m origin d :
  FindFrame b G m origin d -> U (regs origin R15) = Z.of_nat (tableAddress G) ->
  NameSlot d 11 (afterNanonFind b) ->
  regs d RAX = W 0 -> regs d RDI = W 0 -> regs d R8 = W 7 -> regs d R9 = W 0 ->
  NanonFindPath b 2 (NanonMiss b G m origin) (State d (nanonFindOffset b 346)).
Proof.
  intros Frame Base Ret AX DI Eight Nine. pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_346 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_nanon_find_step b _ _ (findRelease d) _ _ _ (nanon_find_code_350 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (U (afterNanonFind b)).
  split; [rewrite find_release_sp; exact Ret|].
  rewrite W_U. exact (find_returned b G m origin d Frame Base AX DI Eight Nine).
Qed.

Lemma paired_find_results b G m origin d :
  FindFrame b G m origin d -> U (regs origin R15) = Z.of_nat (tableAddress G) ->
  NameSlot d 11 (afterNanonFind b) -> regs d R12 = W 0 -> regs d R13 = W 7 ->
  NanonFindPath b 7 (NanonMiss b G m origin) (State d (nanonFindOffset b 172)).
Proof.
  intros Frame Base Ret Zero Seven. pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (paired_nanon_find_step b _ _ d _ _ _ (nanon_find_code_172 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (x := setReg d RDI (W 0)).
  eapply (paired_nanon_find_step b _ _ x _ _ _ (nanon_find_code_179 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (y := setReg x R8 (regs x R13)).
  eapply (paired_nanon_find_step b _ _ y _ _ _ (nanon_find_code_182 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (z := setReg y R9 (regs y R12)).
  eapply (paired_nanon_find_step b _ _ z _ _ _ (nanon_find_code_185 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (t := setReg z RAX (W 0)).
  eapply (paired_nanon_find_step b _ _ t _ _ _ (nanon_find_code_192 b)); [exact Image|].
  assert (Same : Unchanged d t) by (constructor; reflexivity).
  exact (paired_find_epilogue b G m origin t (find_unchanged b G m origin d t Frame Same)
    Base (reader_slot_unchanged d t 11 (afterNanonFind b) Same Ret)
    eq_refl eq_refl Seven Zero).
Qed.

Theorem paired_first_probe_miss b G m origin s :
  LayoutOk G -> layoutTable G = checkerTable -> ProbeCells m ->
  U (regs origin R15) = Z.of_nat (tableAddress G) ->
  FirstProbe b G m origin s -> NanonFindPath b 18 (NanonMiss b G m origin) s.
Proof.
  intros Layout Table Cells Base [Target Frame Tier Index Capacity Gen Home Key Start Ret].
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Frame, Tier, Index, Capacity, Gen, Home, Start, Ret.
  apply (paired_find_probe_address b d 13 _ (ff_image _ _ _ _ _ Frame) Index Capacity Home Start).
  intros t Same At IndexT HomeT TierT GenT.
  pose proof (find_unchanged b G m origin d t Frame Same) as F.
  assert (Path : regs t RSI = W 0) by now rewrite TierT.
  assert (Control : regs t R9 = W 0) by now rewrite GenT.
  apply (paired_find_probe_guard b G m t 11 _ Layout Table (ff_memory _ _ _ _ _ F)
    (ff_table _ _ _ _ _ F) Path Cells (ff_image _ _ _ _ _ F) At).
  intro f. pose (u := setFlags t f).
  apply (paired_find_probe_miss b G m u 7 _ Table (ff_memory _ _ _ _ _ F)
    (ff_table _ _ _ _ _ F) Path Cells (ff_image _ _ _ _ _ F) At Control).
  intros v Kept Count Slot.
  assert (Stable : Unchanged d v).
  { apply (unchanged_trans d t v Same).
    apply (unchanged_trans t u v); [constructor; reflexivity|exact Kept]. }
  apply (paired_find_results b G m origin v (find_unchanged b G m origin d v Frame Stable)
    Base (reader_slot_unchanged d v 11 (afterNanonFind b) Stable Ret)).
  - rewrite Count. change (regs t R12 = W 0). now rewrite IndexT.
  - rewrite Slot. change (regs t R13 = W 7). now rewrite HomeT.
Qed.

Theorem paired_nanon_find_miss b G input pins ret origin s :
  LayoutOk G -> layoutTable G = checkerTable ->
  AtNanonFind b G (presized input pins) ret origin s ->
  NanonFindImage b (dmem (machine s)) -> NanonFindOffStack b G ->
  NanonFindPath b 42 (NanonMiss b G (presized input pins) (machine s)) s.
Proof.
  intros Layout Table At Image Apart.
  refine (reader_then (nanonFindTick b) b 24 18
    (FirstProbe b G (presized input pins) (machine s))
    (NanonMiss b G (presized input pins) (machine s)) s
    (paired_nanon_find_head b G input pins ret origin s Layout Table At Image Apart) _).
  intros t Probe. exact (paired_first_probe_miss b G (presized input pins) (machine s) t
    Layout Table (probe_cells input pins) (find_table _ _ _ _ _ _ At) Probe).
Qed.

End X64ProbeNumericMiss.
