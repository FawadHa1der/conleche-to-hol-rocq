(** Execute the limit comparison and a single byte-to-word iteration
    in the instruction stream. Both reads and the store use live memory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CompilerBin X64CheckAPinStart X64RomNamesHead X64RomNameBytes
  X64RomBlock X64RomBlockOps X64RomCopyPrepSteps X64RomScanSteps
  X64RomCopyBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CompilerBin X64CheckAPinStart X64RomNamesHead X64RomNameBytes
  X64RomBlock X64RomBlockOps X64RomCopyPrepSteps X64RomScanSteps
  X64RomCopyBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCopySteps.
Local Opaque resume X64.store load.

Definition checkSrc d limit :=
  setFlags d (subFlags (regs d RCX) limit (sub (regs d RCX) limit)).
Definition incrBy d r amount :=
  let x := W amount in let y := regs d r in let v := add x y in
  setReg (setFlags d (addFlags x y v)) r v.

Lemma indirect d r : addr d (slot r 0) = regs d r.
Proof.
  change (W (U (regs d r)+0+0) = regs d r).
  now rewrite !Z.add_0_r, W_U.
Qed.

Lemma compare_src {b i n Q} d limit :
  BlockRow copyBlock b i 5 (W 0) (Cmp (Reg RCX) (RM (Mem (localAddr 13)))) ->
  BlockImage copyBlock b (dmem d) -> NameSlot d 13 limit ->
  resume n Q (State (checkSrc d limit) (romNameOffset b (i+5))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Read Next. eapply (block_step d Row Code).
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U limit). split; [exact (slot_value Read)|].
  rewrite W_U. exact Next.
Qed.

Lemma increment {b i n Q r amount} d :
  BlockRow copyBlock b i 4 (W 0) (Bin Add (Reg r) (Imm amount)) ->
  BlockImage copyBlock b (dmem d) ->
  resume n Q (State (incrBy d r amount) (romNameOffset b (i+4))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Next. eapply (block_step d Row Code).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Definition limitSum d := addReg (setReg d RAX (W 2)) RAX RCX.
Definition spillLimit d limit := pinWrite (limitSum d) 104 limit.
Definition enter d limit := checkSrc (spillLimit d limit) limit.

Lemma below_limit d limit :
  U (regs d RCX) < U limit -> test CAE (status (checkSrc d limit)) = false.
Proof.
  intro Less. change (test CAE (subFlags (regs d RCX) limit (sub (regs d RCX) limit)) = false).
  rewrite cmp_unsigned_above_equal, (proj2 (Z.ltb_lt _ _) Less). reflexivity.
Qed.

Local Lemma limit_tail b d limit n Q :
  BlockImage copyBlock b (dmem d) -> NameSlot d 13 limit ->
  U (regs d RCX) < U limit ->
  resume n Q (State (checkSrc d limit) (romNameOffset b 727)) ->
  resume (2+n) Q (State d (romNameOffset b 720)).
Proof.
  intros Image Slot Less Next.
  eapply (compare_src d limit (op_720 b) Image Slot).
  exact (fall (checkSrc d limit) (op_725 b) Image (below_limit d limit Less) Next).
Qed.
Local Opaque checkSrc.

Lemma begin_copy b d limit n Q :
  BlockImage copyBlock b (dmem d) -> NameSlot d 7 (W 2) ->
  add (regs d RCX) (W 2) = limit -> U (regs d RCX) < U limit ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 104) = Some old) ->
  BlockImage copyBlock b (dmem (spillLimit d limit)) ->
  NameSlot (spillLimit d limit) 13 limit ->
  resume n Q (State (enter d limit) (romNameOffset b 727)) ->
  resume (5+n) Q (State d (romNameOffset b 707)).
Proof.
  intros Code Count Sum Less Own NextCode Saved Next.
  eapply (get_slot d (W 2) (op_707 b) Code Count).
  eapply (add_register (setReg d RAX (W 2)) (op_712 b) Code).
  eapply (set_slot (limitSum d) limit (op_715 b) Code Sum Own).
  unfold enter in Next.
  exact (limit_tail b (spillLimit d limit) limit n Q NextCode Saved Less Next).
Qed.
Local Transparent checkSrc.

Definition moved d ch dst :=
  setMem (setReg d RAX (W (UB ch))) (X64.store 8 (dmem d) dst (U (W (UB ch)))).
Definition advanced d := incrBy (incrBy d RCX 1) RDX 8.
Definition finish d ch dst limit := checkSrc (advanced (moved d ch dst)) limit.
Definition destination b (more : bool) := if more then romNameOffset b 727 else romNameOffset b 749.

Lemma write_copy b d ch dst n Q :
  BlockImage copyBlock b (dmem d) ->
  load 1 (dmem d) (regs d RCX) = Some (UB ch) ->
  regs d RDX = dst -> (exists old, load 8 (dmem d) dst = Some old) ->
  resume n Q (State (moved d ch dst) (romNameOffset b 734)) ->
  resume (2+n) Q (State d (romNameOffset b 727)).
Proof.
  intros Code Read Dst Own Next.
  eapply (get_byte d ch (op_727 b) Code); [now rewrite indirect|].
  eapply (block_step (setReg d RAX (W (UB ch))) (op_731 b) Code).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite indirect. change (regs (setReg d RAX (W (UB ch))) RDX) with (regs d RDX).
  rewrite Dst. apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma copy_tail b d limit more n Q :
  BlockImage copyBlock b (dmem d) -> NameSlot d 13 limit ->
  (U (add (W 1) (regs d RCX)) <? U limit) = more ->
  resume n Q (State (checkSrc (advanced d) limit) (destination b more)) ->
  resume (4+n) Q (State d (romNameOffset b 734)).
Proof.
  intros Code Slot Test Next.
  eapply (increment d (op_734 b) Code).
  eapply (increment (incrBy d RCX 1) (op_738 b) Code).
  eapply (compare_src (advanced d) limit (op_742 b) Code Slot).
  pose (t := checkSrc (advanced d) limit).
  assert (Flag : test CB (status t) = more).
  { exact (eq_trans (cmp_unsigned_below (add (W 1) (regs d RCX)) limit) Test). }
  destruct more.
  - exact (take t (op_747 b) Code Flag Next).
  - exact (fall t (op_747 b) Code Flag Next).
Qed.

Lemma one_copy b d ch dst limit more n Q :
  BlockImage copyBlock b (dmem d) ->
  load 1 (dmem d) (regs d RCX) = Some (UB ch) ->
  regs d RDX = dst -> (exists old, load 8 (dmem d) dst = Some old) ->
  BlockImage copyBlock b (dmem (moved d ch dst)) ->
  NameSlot (moved d ch dst) 13 limit ->
  (U (add (W 1) (regs d RCX)) <? U limit) = more ->
  resume n Q (State (finish d ch dst limit) (destination b more)) ->
  resume (6+n) Q (State d (romNameOffset b 727)).
Proof.
  intros Code Read Dst Own Saved Slot Test Next.
  exact (write_copy b d ch dst (4+n)%nat Q Code Read Dst Own
    (copy_tail b (moved d ch dst) limit more n Q Saved Slot Test Next)).
Qed.

Lemma inc_src d ch dst limit :
  regs (finish d ch dst limit) RCX = add (regs d RCX) (W 1).
Proof. exact (add_comm (W 1) (regs d RCX)). Qed.
Lemma inc_dst d ch dst limit :
  regs (finish d ch dst limit) RDX = add (regs d RDX) (W 8).
Proof. exact (add_comm (W 8) (regs d RDX)). Qed.
End X64RomCopySteps.
