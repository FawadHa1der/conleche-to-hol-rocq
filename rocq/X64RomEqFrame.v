(** Recover the caller's locals across intern_nstr from its actual TPost.
    The saved cursor, byte count and return PC all lie above the callee's
    writable stack prefix. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64RomNamesBytes X64RomNamesHead X64RomNameHead X64RomParentFrame
  X64RomArenaRun X64RomCopyPrepRun X64RomCopyRun X64RomCommitRun
  X64RomStringCallRun AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64RomNamesBytes X64RomNamesHead X64RomNameHead X64RomParentFrame
  X64RomArenaRun X64RomCopyPrepRun X64RomCopyRun X64RomCommitRun
  X64RomStringCallRun AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomEqFrame.
Local Opaque load.

Lemma restored_top G d t : TPost G 0 d t ->
  U (regs t RSP) = U (regs d RSP) + 8.
Proof.
  intro Post. pose proof (tp_stack Post) as Top. unfold frameTop in Top.
  pose proof (U_range (regs d RSP)). pose proof (U_range (regs t RSP)). lia.
Qed.

Lemma restored_sp G d t : TPost G 0 d t ->
  regs t RSP = add (regs d RSP) (W 8).
Proof.
  intro Post. unfold add. change (U (W 8)) with 8.
  rewrite <- (restored_top G d t Post). symmetry. apply W_U.
Qed.

Lemma protected_slot G d t j val :
  LayoutOk G -> FrameBounds G t 14 -> TPost G 0 d t -> (j <= 14)%nat ->
  NameSlot d (Datatypes.S j) val -> NameSlot t j val.
Proof.
  intros Layout Bounds Post J Old.
  assert (At : offset (regs t RSP) (8*j) = offset (regs d RSP) (8*Datatypes.S j)).
  { rewrite (restored_sp G d t Post).
    change (offset (offset (regs d RSP) 8) (8*j) = offset (regs d RSP) (8*Datatypes.S j)).
    rewrite offset_add. f_equal. lia. }
  unfold NameSlot in Old |- *. rewrite <- At in Old. rewrite <- Old.
  apply load_ext. intros k K.
  rewrite offset_add, <- (address_coordinate (regs t RSP)), address_offset.
  pose proof (tp_stack Post) as Top. unfold FrameBounds, frameTop in Bounds.
  assert (Stack : InStack G (Z.to_nat (U (regs t RSP)) + (8*j+k)))
    by (unfold InStack; lia).
  apply (pres_same (tp_memory Post)).
  - pose proof (layout_stack_end Layout). unfold InStack in Stack. lia.
  - lia.
  - exact (@layout_stack_array G Layout _ Stack).
  - intro Hit. exact (@layout_table_stack G Layout _ (@result_in_table G _ Hit) Stack).
  - intro Hit. exact (@layout_table_stack G Layout _ (@global_in_table G _ Hit) Stack).
Qed.

Record CallerSlots b G d : Prop := {
  cs_bounds : FrameBounds G d 14;
  cs_space : U (regs d RSP) - Z.of_nat (stackLow G) = 1073741544;
  cs_table : U (regs d R15) = Z.of_nat (tableAddress G);
  cs_fuel : U (regs d R14) <= 4611686018427366515;
  cs_cursor : NameSlot d 3 (W 2);
  cs_word : NameSlot d 4 (W 2);
  cs_ret : NameSlot d 14 (afterRomNameCall b)
}.

Theorem caller_slots b G input pins origin v t :
  LayoutOk G -> StringEntryResult b G input pins origin v ->
  TPost G 0 (machine v) t -> CallerSlots b G t.
Proof.
  intros Layout Entry Post.
  destruct (se_prior _ _ _ _ _ _ Entry) as [u [Commit [Call Shift]]].
  destruct (cm_prior _ _ _ _ _ _ Commit) as [c [Copy [_ Keep]]].
  destruct (copy_prior _ _ _ _ _ _ Copy) as [p [Prep [_ Slots]]].
  destruct (cp_prior _ _ _ _ _ _ Prep) as [a [Arena Same]].
  assert (SP : regs t RSP = regs (machine u) RSP).
  { rewrite (restored_sp G (machine v) t Post), Call.
    cbn [stringEntry machine]. rewrite call_stack. unfold callSP.
    rewrite burned_frame by discriminate. apply sub_add_restore. }
  assert (Bounds : FrameBounds G t 14).
  { unfold FrameBounds, frameTop. rewrite SP. exact (cm_bounds _ _ _ _ _ _ Commit). }
  assert (Pass : forall j w, (j <= 14)%nat -> j <> 5%nat -> j <> 13%nat ->
      NameSlot (machine p) j w -> NameSlot t j w).
  { intros j w J J5 J13 Read.
    exact (protected_slot G (machine v) t j w Layout Bounds Post J
      (Shift j w J (Keep j w J J5 (Slots j w J J13 Read)))). }
  constructor.
  - exact Bounds.
  - rewrite (restored_top G (machine v) t Post).
    pose proof (se_space _ _ _ _ _ _ Entry). lia.
  - rewrite (tp_table Post). exact (se_table _ _ _ _ _ _ Entry).
  - rewrite <- (se_fuel _ _ _ _ _ _ Entry). exact (tp_fuel Post).
  - apply Pass; try lia. exact (reader_slot_unchanged _ _ _ _ Same
      (ar_cursor _ _ _ _ _ _ Arena)).
  - apply Pass; try lia. exact (cp_word _ _ _ _ _ _ Prep).
  - apply Pass; try lia. exact (pf_ret _ _ _ _ _ _ (cp_frame _ _ _ _ _ _ Prep)).
Qed.
End X64RomEqFrame.
Print Assumptions X64RomEqFrame.protected_slot X64RomEqFrame.caller_slots.
