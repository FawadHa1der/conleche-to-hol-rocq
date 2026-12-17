(** On an ordinary return from intern_ls, reconstruct all five caller
    slots and the caller's own return word. The 120-byte callee frame
    below RSP does not grant the caller a 120-byte region above RSP. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64RomNamesHead X64RomEqFrame X64RomPairFrame X64RomLsFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLStackFrames AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames
  X64RomNamesHead X64RomEqFrame X64RomPairFrame X64RomLsFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLStackFrames AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomLsRestore.
Local Opaque load.

Lemma reserved_slot G t u j val :
  LayoutOk G -> FrameBounds G u 5 -> TPost G 0 t u -> (j <= 5)%nat ->
  NameSlot t (Datatypes.S j) val -> NameSlot u j val.
Proof.
  intros Layout Bounds Post J Old.
  assert (At : offset (regs u RSP) (8*j) = offset (regs t RSP) (8*Datatypes.S j)).
  { rewrite (restored_sp G t u Post).
    change (offset (offset (regs t RSP) 8) (8*j) = offset (regs t RSP) (8*Datatypes.S j)).
    rewrite offset_add. f_equal. lia. }
  unfold NameSlot in Old |- *. rewrite <- At in Old. rewrite <- Old.
  apply load_ext. intros k K.
  rewrite offset_add, <- (address_coordinate (regs u RSP)), address_offset.
  pose proof (tp_stack Post) as Top. unfold FrameBounds, frameTop in Bounds.
  assert (Stack : InStack G (Z.to_nat (U (regs u RSP)) + (8*j+k)))
    by (unfold InStack; lia).
  apply (pres_same (tp_memory Post)).
  - pose proof (layout_stack_end Layout). unfold InStack in Stack. lia.
  - lia.
  - exact (@layout_stack_array G Layout _ Stack).
  - intro Hit. exact (@layout_table_stack G Layout _ (@result_in_table G _ Hit) Stack).
  - intro Hit. exact (@layout_table_stack G Layout _ (@global_in_table G _ Hit) Stack).
Qed.

Record LsRestored G d u : Prop := {
  lr_space : Distance G u = 1073741712;
  lr_table : U (regs u R15) = Z.of_nat (tableAddress G);
  lr_fuel : U (regs u R14) <= U (regs d R14) - 1;
  lr_bounds : FrameBounds G u 5;
  lr_room : CallRoom G u;
  lr_cursor : NameSlot u 0 (regs d RAX);
  lr_above : forall j w, (1 <= j <= 5)%nat -> NameSlot d j w -> NameSlot u j w
}.

Theorem ls_restored b G h d s u :
  LayoutOk G -> StackSize G -> LsEntry b G h d s ->
  TPost G 0 (machine s) u -> LsRestored G d u.
Proof.
  intros Layout Size Entry Post.
  assert (Space : Distance G u = 1073741712).
  { pose proof (ls_space _ _ _ _ _ Entry) as Dist.
    unfold Distance in Dist |- *. rewrite (restored_top _ _ _ Post). lia. }
  destruct (post_bounds G u Size Space) as [Bounds Room].
  constructor.
  - exact Space.
  - rewrite (tp_table Post). exact (ls_table _ _ _ _ _ Entry).
  - rewrite <- (ls_fuel _ _ _ _ _ Entry). exact (tp_fuel Post).
  - exact Bounds.
  - exact Room.
  - exact (reserved_slot G (machine s) u 0 (regs d RAX) Layout Bounds Post ltac:(lia)
      (ls_local _ _ _ _ _ Entry)).
  - intros j w J Old.
    exact (reserved_slot G (machine s) u j w Layout Bounds Post ltac:(lia)
      (ls_above _ _ _ _ _ Entry j w J Old)).
Qed.

End X64RomLsRestore.
