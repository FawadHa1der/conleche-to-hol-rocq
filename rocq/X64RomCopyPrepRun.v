(** The 25 instructions finish before the first write in Copy8W.
    All earlier local slots and the memory relation are preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PinReads X64PresizeGroups
  X64PresizeReads X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag
  X64RomParentFrame X64RomParentSteps X64RomBlock X64RomBlockFrame X64RomSpanRun
  X64RomArenaSource X64RomArenaReads X64RomArenaRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomCopyPrepBytes X64RomCopyPrepSource
  X64RomCopyWindow X64RomCopyPrepSteps AguaL AguaLTable AguaLTableFacts
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckLoadedNanonPush AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64Memory X64PinReads X64PresizeGroups
  X64PresizeReads X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag
  X64RomParentFrame X64RomParentSteps X64RomBlock X64RomBlockFrame X64RomSpanRun
  X64RomArenaSource X64RomArenaReads X64RomArenaRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomCopyPrepBytes X64RomCopyPrepSource
  X64RomCopyWindow X64RomCopyPrepSteps AguaLTable AguaLTableFacts
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyPrepRun.
Lemma data_slot : base64 checkerTable (AguaL.tier0 0) = 32.
Proof. vm_compute. reflexivity. Qed.

Local Opaque load X64.store resume checkerTable nanonPushed AguaCheckerInlinedData0001.
Lemma table_address G d off :
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RDX = regs d R15 ->
  addr d (slot RDX off) = tableCell G off.
Proof.
  intros Table Reg.
  change (W (U (regs d RDX) + off + 0) = W (Z.of_nat (tableAddress G) + off)).
  now rewrite Reg, Table, Z.add_0_r.
Qed.

Lemma copy_descriptors {b G input pins origin d} :
  layoutTable G = checkerTable -> ParentFrame b G input pins origin d ->
  regs d RDX = regs d R15 ->
  load 8 (dmem d) (addr d (slot RDX 1496)) = Some (U (W 4294967296)) /\
  load 8 (dmem d) (addr d (slot RDX 32)) = Some (U (headerBase G 0)).
Proof.
  intros Table [M _ _ Base _ _ _ _ _ _ _] Reg.
  destruct arena_slot as [Dom Len]. pose proof data_slot as Ptr.
  rewrite <- Table in Dom, Len, Ptr. split.
  - rewrite (table_address G d 1496 Base Reg), <- Len, <- (arena_words input pins),
      (mem_size64 M _ Dom).
    exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
  - rewrite (table_address G d 32 Base Reg), <- Ptr.
    exact (mem_base M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Record PrepResult b G input pins origin v : Prop := {
  cp_pc : pc v = romNameOffset b 707;
  cp_frame : ParentFrame b G input pins origin (machine v);
  cp_image : BlockImage prepBlock b (dmem (machine v));
  cp_prior : exists u, ArenaResult b G input pins origin u /\ Unchanged (machine u) (machine v);
  cp_handle : NameSlot (machine v) 2 (W 0);
  cp_word : NameSlot (machine v) 4 (W 2);
  cp_start : NameSlot (machine v) 6 (W 10);
  cp_size : NameSlot (machine v) 7 (W 2);
  cp_ptr : NameSlot (machine v) 8 (W 0);
  cp_tier : NameSlot (machine v) 10 (W 0);
  cp_index : NameSlot (machine v) 11 (W 0);
  cp_next : regs (machine v) RDI = W 2;
  cp_src : regs (machine v) RCX = offset (pinBase G) 10;
  cp_dst : regs (machine v) RDX = headerBase G 0;
  cp_acc : regs (machine v) RAX = headerBase G 0;
  cp_source : CopySource input pins
}.

Definition PrepFinish b G input pins origin start v :=
  PrepResult b G input pins origin v /\ regs (machine v) RSP = regs start RSP /\
    Preserves G start (machine v).

Local Lemma prep_destination b G input pins origin u d :
  layoutTable G = checkerTable -> ArenaResult b G input pins origin u ->
  CopySource input pins -> Live prepBlock b G input pins origin (machine u) d ->
  Unchanged (machine u) d -> regs d RDI = W 2 ->
  regs d RCX = offset (pinBase G) 10 -> regs d RDX = regs d R15 ->
  resume 11 (PrepFinish b G input pins origin (machine u)) (State d (romNameOffset b 654)).
Proof.
  intros Table Prior Source F Same Count Src Reg.
  pose (Q := PrepFinish b G input pins origin (machine u)).
  pose proof (reader_slot_unchanged _ _ _ _ Same (ar_size _ _ _ _ _ _ Prior)) as Size.
  pose proof (reader_slot_unchanged _ _ _ _ Same (ar_index _ _ _ _ _ _ Prior)) as Pos.
  destruct (copy_descriptors Table (live_parent F) Reg) as [Length Base].
  assert (Bound : U (W 0) + U (W 2) <= U (W 4294967296)).
  { change (0 + 2 <= 4294967296). lia. }
  eapply (range_steps (i:=654%nat) (n:=5%nat) (Q:=Q) d (W 4294967296) (W 2) (W 0)
    (op_654 b) (op_661 b) (op_666 b) (op_672 b) (op_677 b) (op_682 b)
    (live_image F) Length Size Pos Bound).
  intros e [Keep Next KeepC KeepD].
  pose proof (live_same e F Keep) as E.
  assert (At : regs e RDX = regs e R15).
  { rewrite KeepD, Reg. symmetry. exact (same_table _ _ Keep). }
  pose proof (proj2 (copy_descriptors Table (live_parent E) At)) as Read.
  eapply (dest_pointer b e (headerBase G 0) Q (live_image E) Read
    (reader_slot_unchanged _ _ _ _ Keep Pos)).
  intros t Last Next' RCX' Dst Acc.
  pose proof (live_same t E Last) as T.
  pose proof (unchanged_trans _ _ _ Same (unchanged_trans _ _ _ Keep Last)) as AllSame.
  split; [|exact (conj (live_sp T) (live_keep T))]. constructor.
  - reflexivity.
  - exact (live_parent T).
  - exact (live_image T).
  - exists u. exact (conj Prior AllSame).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_handle _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_word _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_start _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_size _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_ptr _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_tier _ _ _ _ _ _ Prior)).
  - exact (reader_slot_unchanged _ _ _ _ AllSame (ar_index _ _ _ _ _ _ Prior)).
  - exact (eq_trans Next' (eq_trans Next Count)).
  - exact (eq_trans RCX' (eq_trans KeepC Src)).
  - exact Dst.
  - exact Acc.
  - exact Source.
Qed.

Theorem read_copy_prep b G input pins extra origin u :
  FrameAccess prepBlock b G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  ArenaResult b G input pins origin u -> BlockImage prepBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 25 u bits = Some (v,rest) /\
    PrepResult b G input pins origin v /\
    regs (machine v) RSP = regs (machine u) RSP /\ Preserves G (machine u) (machine v).
Proof.
  intros Access Table Prefix Prior Image bits.
  pose (d := machine u). pose (Q := PrepFinish b G input pins origin d).
  refine (runs 25 Q u _ bits).
  refine (resume_at_pc 25 Q u _ (ar_pc _ _ _ _ _ _ Prior) _).
  pose proof (live_start (ar_frame _ _ _ _ _ _ Prior) Image) as F.
  pose (limit := address (List.length pins)).
  destruct (pin_limit (wb_layout _ _ _ Access) Table Prefix (live_parent F)) as [Length Room].
  pose proof (ar_size _ _ _ _ _ _ Prior) as Size.
  pose proof (ar_start _ _ _ _ _ _ Prior) as Start.
  assert (Bound : U (W 10) + U (W 2) <= U limit).
  { change (10 + 2 <= U (address (List.length pins))). lia. }
  eapply (range_steps (i:=589%nat) (n:=19%nat) (Q:=Q) d limit (W 2) (W 10)
    (op_589 b) (op_596 b) (op_601 b) (op_607 b) (op_612 b) (op_617 b)
    Image Length Size Start Bound).
  intros e [Keep Next _ _].
  pose proof (live_same e F Keep) as E.
  pose proof (live_parent E) as Parent.
  pose proof (reader_base_address G (nanonPushed input pins) e Table
    (pf_memory _ _ _ _ _ _ Parent) (pf_table _ _ _ _ _ _ Parent)) as Base.
  eapply (source_pointer b e (pinBase G) 15 Q (live_image E) Base
    (reader_slot_unchanged _ _ _ _ Keep Start)).
  intros a A NextA Src.
  pose proof (live_same a E A) as FA.
  pose proof (unchanged_trans _ _ _ Keep A) as ToA.
  eapply (tier_pointer b a 11 Q (live_image FA)
    (reader_slot_unchanged _ _ _ _ ToA (ar_tier _ _ _ _ _ _ Prior))).
  intros c C NextC SrcC Reg.
  exact (prep_destination b G input pins origin u c Table Prior (generated_copy input pins extra Prefix)
    (live_same c FA C) (unchanged_trans _ _ _ ToA C)
    (eq_trans NextC (eq_trans NextA (eq_trans Next (ar_next _ _ _ _ _ _ Prior))))
    (eq_trans SrcC Src) Reg).
Qed.

End X64RomCopyPrepRun.
