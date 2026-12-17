(** Scalar numeric rules from the successful guard through RET.
    Each of the four writes needs its own live image, reloaded array
    base and destination ownership. The first three also reload their
    payload from the caller's frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64PresizeReads X64NanonPushMemory X64RomNamesHead X64RomNamesDispatch
  X64RomBlockOps X64NanonResumeNumeric X64ReservedRows X64RomSortBytes X64RomPublishBytes
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64PresizeReads X64NanonPushMemory X64RomNamesHead X64RomNamesDispatch
  X64RomBlockOps X64NanonResumeNumeric X64ReservedRows X64RomSortBytes X64RomPublishBytes
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishSteps.
Local Opaque load X64.store resume.

Definition handleBase G d v := setReg (setReg d RAX v) RCX (headerBase G 128).
Definition handleWrite G d k v := heapWrite G (handleBase G d v) 128 k v.
Definition countBase G d := setReg d RAX (headerBase G 128).
Definition countWrite G d := heapWrite G (countBase G d) 128 0 (W 1).
Definition returned d := namesPop (namesRelease (setReg d RAX (W 0))).

Lemma handle_address G d k v :
  addr (handleBase G d v) (slot RCX (Z.of_nat (8*k))) = cell G 128 k.
Proof.
  change (W (U (headerBase G 128) + Z.of_nat (8*k) + 0) = offset (headerBase G 128) (8*k)).
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma handle_steps b G d j k i v n Q :
  ReservedRow (afterSort b) publishOctets i 5 (W 0) (getLocal RAX j) ->
  ReservedRow (afterSort b) publishOctets (i+5) 7 (W 0)
    (Mov64 (Reg RCX) (RM (Mem (slot R15 1120)))) ->
  ReservedRow (afterSort b) publishOctets (i+5+7) 7 (W 0)
    (Mov64 (Mem (slot RCX (Z.of_nat (8*k)))) (RM (Reg RAX))) ->
  PublishImage b (dmem d) -> NameSlot d j v ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 k) = Some old) ->
  resume n Q (State (handleWrite G d k v) (publishPC b (i+5+7+7))) ->
  resume (3+n) Q (State d (publishPC b i)).
Proof.
  intros Fetch BaseRow Store Image Slot Base Own Next.
  eapply (reserved_step d Fetch Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U v).
  split; [exact (slot_value Slot)|]. rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (setReg d RAX v) BaseRow Image).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 128)).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (handleBase G d v) Store Image).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite handle_address. apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma ls_steps b G d v n Q :
  PublishImage b (dmem d) -> NameSlot d 1 v ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 52) = Some old) ->
  resume n Q (State (handleWrite G d 52 v) (publishPC b 45)) ->
  resume (3+n) Q (State d (publishPC b 26)).
Proof.
  exact (handle_steps b G d 1 52 26 v n Q
    (publish_op_26 b) (publish_op_31 b) (publish_op_38 b)).
Qed.

Lemma zero_steps b G d v n Q :
  PublishImage b (dmem d) -> NameSlot d 2 v ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 53) = Some old) ->
  resume n Q (State (handleWrite G d 53 v) (publishPC b 64)) ->
  resume (3+n) Q (State d (publishPC b 45)).
Proof.
  exact (handle_steps b G d 2 53 45 v n Q
    (publish_op_45 b) (publish_op_50 b) (publish_op_57 b)).
Qed.

Lemma sort_steps b G d v n Q :
  PublishImage b (dmem d) -> NameSlot d 4 v ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 54) = Some old) ->
  resume n Q (State (handleWrite G d 54 v) (publishPC b 83)) ->
  resume (3+n) Q (State d (publishPC b 64)).
Proof.
  exact (handle_steps b G d 4 54 64 v n Q
    (publish_op_64 b) (publish_op_69 b) (publish_op_76 b)).
Qed.

Lemma count_address G d : addr (countBase G d) (slot RAX 0) = cell G 128 0.
Proof.
  change (W (U (headerBase G 128) + 0 + 0) = offset (headerBase G 128) 0).
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma count_steps b G d n Q :
  PublishImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 0) = Some old) ->
  resume n Q (State (countWrite G d) (publishPC b 97)) ->
  resume (2+n) Q (State d (publishPC b 83)).
Proof.
  intros Image Base Own Next.
  eapply (reserved_step d (publish_op_83 b) Image).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G 128)).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  eapply (reserved_step (countBase G d) (publish_op_90 b) Image).
  cbn [interp readOp writeRM]. rewrite count_address.
  apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma return_steps b d ret n Q :
  PublishImage b (dmem d) -> NameSlot d 5 ret ->
  resume n Q (State (returned d) ret) ->
  resume (4+n) Q (State d (publishPC b 97)).
Proof.
  intros Image Slot Next.
  eapply (reserved_step d (publish_op_97 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (out := setReg d RAX (W 0)).
  eapply (reserved_step out (publish_op_104 b) Image).
  cbn [interp All].
  eapply (reserved_step out (publish_op_113 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (namesRelease out) (publish_op_117 b) Image).
  cbn [interp]. apply readMem_wp. exists (U ret).
  split; [rewrite names_release_sp; exact Slot|].
  rewrite W_U. exact Next.
Qed.

Lemma handle_memory G d k v :
  dmem (handleWrite G d k v) = dmem (heapWrite G d 128 k v).
Proof. reflexivity. Qed.
Lemma count_memory G d :
  dmem (countWrite G d) = dmem (heapWrite G d 128 0 (W 1)).
Proof. reflexivity. Qed.
Lemma handle_register G d k v r : r <> RAX -> r <> RCX ->
  regs (handleWrite G d k v) r = regs d r.
Proof.
  intros A C. unfold handleWrite, heapWrite, handleBase. cbn [regs setMem setReg].
  rewrite !putReg_other by assumption. reflexivity.
Qed.
Lemma count_register G d r : r <> RAX -> regs (countWrite G d) r = regs d r.
Proof.
  intro A. unfold countWrite, heapWrite, countBase. cbn [regs setMem setReg].
  rewrite putReg_other by assumption. reflexivity.
Qed.
Lemma returned_memory d : dmem (returned d) = dmem d.
Proof. reflexivity. Qed.
Lemma returned_rax d : regs (returned d) RAX = W 0.
Proof. reflexivity. Qed.
Lemma returned_register d r : r <> RAX -> r <> RSP -> regs (returned d) r = regs d r.
Proof.
  intros A SP. unfold returned, namesPop, namesRelease. cbn [regs setReg setFlags].
  rewrite !putReg_other by assumption. reflexivity.
Qed.
Lemma returned_sp d : regs (returned d) RSP = add (add (W 40) (regs d RSP)) (W 8).
Proof. reflexivity. Qed.
Lemma returned_unsigned G d :
  LayoutOk G -> FrameBounds G d 5 -> U (regs (returned d) RSP) = U (regs d RSP) + 48.
Proof.
  intros Layout Bounds. rewrite returned_sp, !add_unsigned.
  change (U (W 40)) with 40. change (U (W 8)) with 8.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds.
  rewrite (Z.mod_small (40 + U (regs d RSP))) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

End X64RomPublishSteps.
