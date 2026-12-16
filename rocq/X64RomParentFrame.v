(** Rebuild the outer reader frame after the child RET. Recover the
    outer tag, original cursor and return PC from the actual stack.
    All writes stay in the parent's fourteen local words. *)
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
From ConLeche Require Import X64RomNameDispatch X64RomChildBytes X64NanonEpilogueFrame X64NanonEpilogue.
Import X64RomNameDispatch X64RomChildBytes X64NanonEpilogueFrame X64NanonEpilogue.
From ConLeche Require Import X64RomNamesBytes X64RomChildReturn X64RomParentBytes.
Import X64RomNamesBytes X64RomChildReturn X64RomParentBytes.
Module X64RomParentFrame.
Local Opaque load checkerTable presized nanonPushed.

Definition ParentOffStack b G :=
  forall i, ParentRange i -> ~ InStack G (Z.to_nat (U (romNameOffset b i))).

Record ParentFrame b G input pins origin d : Prop := {
  pf_memory : MemRel G (nanonPushed input pins) (dmem d);
  pf_bounds : FrameBounds G d 14;
  pf_stack : U (regs d RSP) + 112 = U (regs origin RSP);
  pf_table : U (regs d R15) = Z.of_nat (tableAddress G);
  pf_fuel : U (regs d R14) = 4611686018427366516;
  pf_vec : zmms d = zmms origin;
  pf_keep : Kept G origin d;
  pf_image : ParentImage b (dmem d);
  pf_start : NameSlot d 0 (W 0);
  pf_tag : NameSlot d 1 (W 1);
  pf_ret : NameSlot d 14 (afterRomNameCall b)
}.

Lemma recover_parent b G input pins origin r u :
  LayoutOk G -> layoutTable G = checkerTable ->
  FrameBounds G (machine u) 14 ->
  AtTagCall b G (presized input pins) (W 0) (afterRomNameCall b) (B 1) origin r ->
  ChildResult b G input pins r u -> ParentImage b (dmem (machine u)) ->
  ParentFrame b G input pins origin (machine u).
Proof.
  intros Layout Table Bounds Call Result Image.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Call) as Dist.
  pose proof (cr_unsigned _ _ _ _ _ _ Result) as SP.
  pose proof (cr_keep _ _ _ _ _ _ Result) as Keep.
  assert (Restore : forall i v, (i <= 14)%nat ->
      NameSlot (machine r) (Datatypes.S i) v -> NameSlot (machine u) i v).
  { intros i v I. exact (restored_slot G (machine r) (machine u) 14 i v Layout Table
      Bounds Keep (cr_sp _ _ _ _ _ _ Result) ltac:(lia) I). }
  constructor.
  - exact (cr_mem _ _ _ _ _ _ Result).
  - exact Bounds.
  - lia.
  - exact (cr_table _ _ _ _ _ _ Result).
  - exact (cr_fuel _ _ _ _ _ _ Result).
  - exact (eq_trans (cr_vec _ _ _ _ _ _ Result) (tc_vec _ _ _ _ _ _ _ _ Call)).
  - intros q Safe Arrays.
    assert (Allowed : ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine r) RSP) <= U q).
    { destruct Safe as [Off|Above]; [left; exact Off|right; lia]. }
    exact (eq_trans (Keep q Allowed Arrays) (tc_keep _ _ _ _ _ _ _ _ Call q Safe)).
  - exact Image.
  - exact (Restore 0%nat (W 0) ltac:(lia) (tc_cursor _ _ _ _ _ _ _ _ Call)).
  - exact (Restore 1%nat (W 1) ltac:(lia) (tc_tag _ _ _ _ _ _ _ _ Call)).
  - exact (Restore 14%nat _ ltac:(lia) (tc_caller_return _ _ _ _ _ _ _ _ Call)).
Qed.

Lemma parent_rax b G input pins origin d v :
  ParentFrame b G input pins origin d ->
  ParentFrame b G input pins origin (setReg d RAX v).
Proof.
  intros [Mem Bounds SP Table Fuel Vec Keep Image Start Tag Ret].
  constructor; [exact Mem|exact Bounds|exact SP|exact Table|exact Fuel|exact Vec|
                exact Keep|exact Image|exact Start|exact Tag|exact Ret].
Qed.

Lemma parent_flags b G input pins origin d f :
  ParentFrame b G input pins origin d ->
  ParentFrame b G input pins origin (setFlags d f).
Proof.
  intros [Mem Bounds SP Table Fuel Vec Keep Image Start Tag Ret].
  constructor; [exact Mem|exact Bounds|exact SP|exact Table|exact Fuel|exact Vec|
                exact Keep|exact Image|exact Start|exact Tag|exact Ret].
Qed.

Lemma parent_store b G input pins origin d i v :
  LayoutOk G -> ParentOffStack b G -> ParentFrame b G input pins origin d ->
  (2 <= i < 14)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some old) /\
  ParentFrame b G input pins origin (pinWrite d (8*i) v) /\
  (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (pinWrite d (8*i) v) q = dmem d q).
Proof.
  intros Layout Apart [Memory Bounds SP Table Fuel Vec Keep Image Start Tag Ret] I.
  assert (Region : StackAddresses G (region (offset (regs d RSP) (8*i)) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 14 (8*i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 14 (8*i+j) Bounds ltac:(lia)). }
  assert (Same : forall q, ~ InStack G (Z.to_nat (U q)) \/ U (regs origin RSP) <= U q ->
      dmem (pinWrite d (8*i) v) q = dmem d q).
  { intros q Safe. apply pin_write_outside. intro Hit.
    destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
    destruct Hit as [j [J Eq]]. subst q. rewrite offset_add in Above.
    assert (Fits : U (offset (regs d RSP) (8*i+j)) = U (regs d RSP) + Z.of_nat (8*i+j)).
    { unfold offset. rewrite U_W. apply Z.mod_small.
      pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
      unfold FrameBounds, frameTop in Bounds. lia. }
    rewrite Fits in Above. lia. }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) (8*i)) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - split; [|intros q Off; exact (Same q (or_introl Off))].
    constructor.
    + unfold pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) (8*i)) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + exact Bounds.
    + exact SP.
    + exact Table.
    + exact Fuel.
    + exact Vec.
    + intros q Safe Arrays. exact (eq_trans (Same q Safe) (Keep q Safe Arrays)).
    + apply (parent_image_frame b _ _ Image).
      intros j Range. exact (Same _ (or_introl (Apart j Range))).
    + exact (reader_slot_other d i 0 v _ ltac:(lia) ltac:(lia) ltac:(lia) Start).
    + exact (reader_slot_other d i 1 v _ ltac:(lia) ltac:(lia) ltac:(lia) Tag).
    + exact (reader_slot_other d i 14 v _ ltac:(lia) ltac:(lia) ltac:(lia) Ret).
Qed.

End X64RomParentFrame.
