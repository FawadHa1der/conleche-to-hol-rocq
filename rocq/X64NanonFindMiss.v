(** First miss in nanon_find. Slot seven of eight selects word 16.
    The array length and selected word are fetched after the two local
    writes. Returning with RAX=RDI=R9=0 and R8=7 takes 18 steps from
    the first loop test, including the real RET. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CompilerBin X64PresizeGroups X64PresizeReads X64RomNamesHead X64RomNameHead
  X64InternNanonBytes X64InternNanonHead X64NanonFindBytes X64NanonFindHead
  AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStackFrames AguaLCheckLoadedPresize AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeGroups X64PresizeReads X64RomNamesHead X64RomNameHead
  X64InternNanonBytes X64InternNanonHead X64NanonFindBytes X64NanonFindHead
  AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStackFrames AguaLCheckLoadedPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonFindMiss.
Local Opaque load checkerTable presized.

Lemma probe_size G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 -> ProbeCells m ->
  let length := AguaL.len64 m (AguaL.tier0 34) in
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 2016)) = Some (U length) /\
  16 < U length.
Proof.
  intros Layout Table M T Tier Cells length.
  destruct (probe_slot G Table) as [Dom Len Base].
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  pose proof (mem_size64 M _ Dom) as Size. split.
  - rewrite (probe_descriptor G d 2016 T Tier), <- Len.
    unfold length, AguaL.len64. rewrite Size. exact (mem_length M High).
  - assert (Inside : (16 < List.length (AguaL.words m (AguaL.tier0 34)))%nat).
    { apply nth_error_Some. pose proof (cells_first _ Cells) as Cell.
      unfold ZeroCell in Cell. rewrite Cell. discriminate. }
    pose proof (@layout_word_end G _ Layout Low High).
    unfold length, AguaL.len64. rewrite U_W, Z.mod_small by lia. lia.
Qed.

Lemma probe_at_home G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) -> ProbeCells m ->
  regs d RBX = headerBase G 34 -> regs d R11 = W 16 ->
  load 8 (dmem d) (addr d (Addr RBX (Some (R11,Sc8)) 0)) = Some (U (W 0)).
Proof.
  intros Table M Cells Base Home. destruct (probe_slot G Table) as [Dom _ _].
  assert (At : addr d (Addr RBX (Some (R11,Sc8)) 0) = offset (headerBase G 34) (8*16)).
  { change (W (U (regs d RBX) + 0 + 8 * U (regs d R11)) =
      W (U (headerBase G 34) + 128)).
    rewrite Base, Home, Z.add_0_r. reflexivity. }
  rewrite At. exact (probe_read G m d 34 16 M Dom (cells_first _ Cells)).
Qed.

Lemma find_probe_address b d n Q :
  NanonFindImage b (dmem d) -> regs d R12 = W 0 -> regs d R10 = W 8 ->
  regs d R13 = W 7 -> NameSlot d 8 (W 2) ->
  (forall t, Unchanged d t -> regs t R11 = W 16 -> regs t R12 = regs d R12 ->
    regs t R13 = regs d R13 -> regs t RSI = regs d RSI -> regs t R9 = regs d R9 ->
    nanonFindRun b n Q (State t (nanonFindOffset b 141))) ->
  nanonFindRun b (5+n) Q (State d (nanonFindOffset b 121)).
Proof.
  intros Image Index Capacity Home Start Next.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_121 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp]. rewrite readReg64, Capacity.
  cbn [All].
  pose (x := setFlags d (subFlags (W 0) (W 8) (sub (W 0) (W 8)))).
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_124 b)); [exact Image|].
  cbn [interp]. change (test CAE (status x)) with false. cbn [All].
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_130 b)); [exact Image|].
  assert (Seven : regs x R13 = W 7) by exact Home.
  cbn [interp readOp]. rewrite readReg64, Seven, writeReg64. cbn [All].
  pose (y := setReg x R11 (W 7)).
  eapply (nanon_find_step b _ _ y _ _ _ (nanon_find_op_133 b)); [exact Image|].
  cbn [interp]. rewrite readReg64.
  assert (Count : shiftCount y (CImm 1) = 1) by reflexivity.
  rewrite Count. change (1 =? 0) with false. change (1 =? 1) with true.
  cbn [All]. intro af. rewrite writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ _ _ _ _ (nanon_find_op_136 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 2)).
  split; [rewrite find_sp64; exact Start|].
  rewrite W_U, readReg64, writeReg64. cbn [All].
  apply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity].
Qed.

Lemma find_probe_guard b G m d n Q :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 -> ProbeCells m ->
  NanonFindImage b (dmem d) -> regs d R11 = W 16 ->
  (forall f, nanonFindRun b n Q (State (setFlags d f) (nanonFindOffset b 155))) ->
  nanonFindRun b (2+n) Q (State d (nanonFindOffset b 141)).
Proof.
  intros Layout Table M T Tier Cells Image Index Next.
  destruct (probe_size G m d Layout Table M T Tier Cells) as [Read Size].
  pose (length := AguaL.len64 m (AguaL.tier0 34)).
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_141 b)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp readRM].
  apply readMem_wp. exists (U length). split; [exact Read|].
  rewrite W_U. cbn [All].
  pose (f := subFlags (W 16) length (sub (W 16) length)).
  assert (Safe : test CAE (status (setFlags d f)) = false).
  { unfold f. cbn [setFlags status]. rewrite cmp_unsigned_above_equal.
    change (U (W 16)) with 16. rewrite (proj2 (Z.ltb_lt 16 (U length)) Size). reflexivity. }
  eapply (nanon_find_step b _ _ (setFlags d f) _ _ _ (nanon_find_op_149 b)); [exact Image|].
  cbn [interp]. rewrite Safe. exact (Next f).
Qed.

Lemma find_probe_miss b G m d n Q :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RSI = W 0 -> ProbeCells m ->
  NanonFindImage b (dmem d) -> regs d R11 = W 16 -> regs d R9 = W 0 ->
  (forall t, Unchanged d t -> regs t R12 = regs d R12 -> regs t R13 = regs d R13 ->
    nanonFindRun b n Q (State t (nanonFindOffset b 172))) ->
  nanonFindRun b (4+n) Q (State d (nanonFindOffset b 155)).
Proof.
  intros Table M T Tier Cells Image Index Gen Next.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_155 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 34)).
  split; [exact (probe_base G m d Table M T Tier)|].
  rewrite W_U, writeReg64. cbn [All].
  pose (x := setReg d RBX (headerBase G 34)).
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_163 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [exact (probe_at_home G m x Table M Cells eq_refl Index)|].
  rewrite W_U, writeReg64. cbn [All].
  pose (y := setReg x RBX (W 0)).
  eapply (nanon_find_step b _ _ y _ _ _ (nanon_find_op_167 b)); [exact Image|].
  assert (Zero : regs y R9 = W 0) by exact Gen.
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64, Zero. cbn [All].
  pose (z := setFlags y (subFlags (W 0) (W 0) (sub (W 0) (W 0)))).
  eapply (nanon_find_step b _ _ z _ _ _ (nanon_find_op_170 b)); [exact Image|].
  cbn [interp]. change (test CA (status z)) with false. cbn [All].
  apply (Next z); [constructor; reflexivity|reflexivity|reflexivity].
Qed.

Record NanonMiss b G m origin s : Prop := {
  miss_pc : pc s = afterNanonFind b;
  miss_memory : MemRel G m (dmem (machine s));
  miss_sp : regs (machine s) RSP = add (regs origin RSP) (W 8);
  miss_table : regs (machine s) R15 = regs origin R15;
  miss_fuel : regs (machine s) R14 = regs origin R14;
  miss_vec : zmms (machine s) = zmms origin;
  miss_keep : NamesKept G origin (machine s);
  miss_rax : regs (machine s) RAX = W 0;
  miss_rdi : regs (machine s) RDI = W 0;
  miss_r8 : regs (machine s) R8 = W 7;
  miss_r9 : regs (machine s) R9 = W 0
}.

Definition findRelease d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 88) sp (add (W 88) sp))) RSP (add (W 88) sp).
Definition findPop d := setReg d RSP (add (regs d RSP) (W 8)).

Lemma find_release_sp d : regs (findRelease d) RSP = offset (regs d RSP) 88.
Proof.
  change (add (W 88) (regs d RSP) = offset (regs d RSP) 88).
  rewrite add_comm. reflexivity.
Qed.

Lemma find_returned b G m origin d :
  FindFrame b G m origin d -> U (regs origin R15) = Z.of_nat (tableAddress G) ->
  regs d RAX = W 0 -> regs d RDI = W 0 -> regs d R8 = W 7 -> regs d R9 = W 0 ->
  NanonMiss b G m origin (State (findPop (findRelease d)) (afterNanonFind b)).
Proof.
  intros [Memory Bounds Space SP Table Fuel Vec Keep Image] Base AX DI Eight Nine.
  constructor; cbn [pc machine].
  - reflexivity.
  - exact Memory.
  - change (add (add (W 88) (regs d RSP)) (W 8) = add (regs origin RSP) (W 8)).
    rewrite SP, (add_comm (W 88)), sub_add_restore. reflexivity.
  - change (regs d R15 = regs origin R15). apply U_injective. now rewrite Table, Base.
  - exact Fuel.
  - exact Vec.
  - exact Keep.
  - exact AX.
  - exact DI.
  - exact Eight.
  - exact Nine.
Qed.

Lemma find_epilogue b G m origin d :
  FindFrame b G m origin d -> U (regs origin R15) = Z.of_nat (tableAddress G) ->
  NameSlot d 11 (afterNanonFind b) ->
  regs d RAX = W 0 -> regs d RDI = W 0 -> regs d R8 = W 7 -> regs d R9 = W 0 ->
  nanonFindRun b 2 (NanonMiss b G m origin) (State d (nanonFindOffset b 346)).
Proof.
  intros Frame Base Ret AX DI Eight Nine. pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_346 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (nanon_find_step b _ _ (findRelease d) _ _ _ (nanon_find_op_350 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (U (afterNanonFind b)).
  split; [rewrite find_release_sp; exact Ret|].
  rewrite W_U. exact (find_returned b G m origin d Frame Base AX DI Eight Nine).
Qed.

Lemma find_results b G m origin d :
  FindFrame b G m origin d -> U (regs origin R15) = Z.of_nat (tableAddress G) ->
  NameSlot d 11 (afterNanonFind b) -> regs d R12 = W 0 -> regs d R13 = W 7 ->
  nanonFindRun b 7 (NanonMiss b G m origin) (State d (nanonFindOffset b 172)).
Proof.
  intros Frame Base Ret Zero Seven. pose proof (ff_image _ _ _ _ _ Frame) as Image.
  eapply (nanon_find_step b _ _ d _ _ _ (nanon_find_op_172 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (x := setReg d RDI (W 0)).
  eapply (nanon_find_step b _ _ x _ _ _ (nanon_find_op_179 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (y := setReg x R8 (regs x R13)).
  eapply (nanon_find_step b _ _ y _ _ _ (nanon_find_op_182 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (z := setReg y R9 (regs y R12)).
  eapply (nanon_find_step b _ _ z _ _ _ (nanon_find_op_185 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (t := setReg z RAX (W 0)).
  eapply (nanon_find_step b _ _ t _ _ _ (nanon_find_op_192 b)); [exact Image|].
  assert (Same : Unchanged d t) by (constructor; reflexivity).
  exact (find_epilogue b G m origin t (find_unchanged b G m origin d t Frame Same)
    Base (reader_slot_unchanged d t 11 (afterNanonFind b) Same Ret)
    eq_refl eq_refl Seven Zero).
Qed.

Theorem first_probe_miss b G m origin s :
  LayoutOk G -> layoutTable G = checkerTable -> ProbeCells m ->
  U (regs origin R15) = Z.of_nat (tableAddress G) ->
  FirstProbe b G m origin s -> nanonFindRun b 18 (NanonMiss b G m origin) s.
Proof.
  intros Layout Table Cells Base [Target Frame Tier Index Capacity Gen Home Key Start Ret].
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Frame, Tier, Index, Capacity, Gen, Home, Start, Ret.
  apply (find_probe_address b d 13 _ (ff_image _ _ _ _ _ Frame) Index Capacity Home Start).
  intros t Same At IndexT HomeT TierT GenT.
  pose proof (find_unchanged b G m origin d t Frame Same) as F.
  assert (Path : regs t RSI = W 0) by now rewrite TierT.
  assert (Control : regs t R9 = W 0) by now rewrite GenT.
  apply (find_probe_guard b G m t 11 _ Layout Table (ff_memory _ _ _ _ _ F)
    (ff_table _ _ _ _ _ F) Path Cells (ff_image _ _ _ _ _ F) At).
  intro f. pose (u := setFlags t f).
  apply (find_probe_miss b G m u 7 _ Table (ff_memory _ _ _ _ _ F)
    (ff_table _ _ _ _ _ F) Path Cells (ff_image _ _ _ _ _ F) At Control).
  intros v Kept Count Slot.
  assert (Stable : Unchanged d v).
  { apply (unchanged_trans d t v Same).
    apply (unchanged_trans t u v); [constructor; reflexivity|exact Kept]. }
  apply (find_results b G m origin v (find_unchanged b G m origin d v Frame Stable)
    Base (reader_slot_unchanged d v 11 (afterNanonFind b) Stable Ret)).
  - rewrite Count. change (regs t R12 = W 0). now rewrite IndexT.
  - rewrite Slot. change (regs t R13 = W 7). now rewrite HomeT.
Qed.

Lemma nanon_find_continue b n k (P Q : state -> Prop) s :
  nanonFindRun b n P s -> (forall t, P t -> nanonFindRun b k Q t) ->
  nanonFindRun b (n+k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s Run Next.
  - apply Next. exact Run.
  - cbn [nanonFindRun] in Run |- *. eapply All_mono; [|exact Run].
    intros t Prefix. apply IH; assumption.
Qed.

Lemma nanon_find_post_map b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> nanonFindRun b n P s -> nanonFindRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [nanonFindRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.

Local Opaque nanonFindRun.
Theorem nanon_find_miss b G input pins ret origin s :
  LayoutOk G -> layoutTable G = checkerTable ->
  AtNanonFind b G (presized input pins) ret origin s ->
  NanonFindImage b (dmem (machine s)) -> NanonFindOffStack b G ->
  nanonFindRun b 42 (NanonMiss b G (presized input pins) (machine s)) s.
Proof.
  intros Layout Table At Image Apart.
  apply (nanon_find_continue b 24 18 _ _ s
    (nanon_find_head b G input pins ret origin s Layout Table At Image Apart)).
  intros t Probe. exact (first_probe_miss b G (presized input pins) (machine s) t
    Layout Table (probe_cells input pins) (find_table _ _ _ _ _ _ At) Probe).
Qed.

Theorem nanon_miss_locals b G m ret origin s t :
  LayoutOk G -> InternNanonOffStack b G -> AtNanonFind b G m ret origin s ->
  NanonMiss b G m (machine s) t ->
  NanonLocals b G m ret origin (machine t).
Proof.
  intros Layout Apart At [PC Memory SP Table Fuel Vec Keep AX DI Eight Nine].
  exact (nanon_after_find b G m ret origin s (machine t) Layout Apart At
    Memory SP Table Vec Keep).
Qed.

End X64NanonFindMiss.
Print Assumptions X64NanonFindMiss.nanon_find_miss.
Print Assumptions X64NanonFindMiss.nanon_miss_locals.
