(** The two capacity checks execute on the same frame. Keep the
    continuation universal over flag values at SHR and all three ANDs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps X64RomBlockFrame
  X64RomArenaBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps X64RomBlockFrame
  X64RomArenaBytes X64NanonResumeNumeric AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomArenaSteps.
Local Lemma finish_now (Q : X64.state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume.

Definition zeroAcc d f := setReg (setFlags d f) RAX (W 0).
Definition readCursor d := setReg d RAX (W 0).
Definition saveCursor d := pinWrite (readCursor d) 64 (W 0).
Definition shifted d f := zeroAcc (setReg d RAX (W 0)) f.
Definition saveTier d f := pinWrite (shifted d f) 80 (W 0).
Definition maskAcc d := setReg d RAX (W 1099511627775).
Definition masked d g := zeroAcc (maskAcc d) g.
Definition saveIndex d g := pinWrite (masked d g) 88 (W 0).

Lemma get_cursor b d n Q :
  BlockImage arenaBlock b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 43072)) = Some (U (W 0)) ->
  OwnedSlot (readCursor d) 8 ->
  resume n Q (State (saveCursor d) (romNameOffset b 482)) ->
  resume (2+n) Q (State d (romNameOffset b 470)).
Proof.
  intros Image Read Owned Next.
  eapply (get_mem d (W 0) (op_470 b) Image Read).
  exact (set_slot (readCursor d) (W 0) (op_477 b) Image eq_refl Owned Next).
Qed.

Lemma get_tier b d n Q :
  BlockImage arenaBlock b (dmem d) -> NameSlot d 8 (W 0) ->
  (forall f, OwnedSlot (shifted d f) 10 /\
    resume n Q (State (saveTier d f) (romNameOffset b 496))) ->
  resume (3+n) Q (State d (romNameOffset b 482)).
Proof.
  intros Image Cursor Next. pose (a := setReg d RAX (W 0)).
  eapply (get_slot d (W 0) (op_482 b) Image Cursor).
  eapply (block_step a (op_487 b) Image).
  cbn [interp]. rewrite readReg64.
  assert (Count : shiftCount a (CImm 40) = 40) by reflexivity.
  rewrite Count. change (40 =? 0) with false. change (40 =? 1) with false.
  cbn [All]. intros aux overflow. rewrite writeReg64. cbn [All].
  pose (f := fromResult (W 0) false aux overflow).
  destruct (Next f) as [Owned Tail].
  exact (set_slot (shifted d f) (W 0) (op_491 b) Image eq_refl Owned Tail).
Qed.

Lemma get_index b d n Q :
  BlockImage arenaBlock b (dmem d) -> NameSlot d 8 (W 0) ->
  (forall g, OwnedSlot (masked d g) 11 /\
    resume n Q (State (saveIndex d g) (romNameOffset b 516))) ->
  resume (3+n) Q (State d (romNameOffset b 496)).
Proof.
  intros Image Cursor Next.
  eapply (block_step d (op_496 b) Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (block_step (maskAcc d) (op_506 b) Image).
  cbn [interp]. rewrite readReg64, memory_operand.
  apply readMem_wp. exists (U (W 0)).
  split; [exact (slot_value Cursor)|]. rewrite W_U.
  cbn [All]. intro aux. rewrite writeReg64. cbn [All].
  pose (g := fromResult (W 0) false aux false).
  destruct (Next g) as [Owned Tail].
  exact (set_slot (masked d g) (W 0) (op_511 b) Image eq_refl Owned Tail).
Qed.

Definition lengthTier d h := zeroAcc (setReg d RAX (W 0)) h.
Definition lengthAcc d h := setReg (lengthTier d h) RAX (W 4294967296).
Definition lengthCell := Addr R15 (Some (RAX,Sc8)) 1496.
Definition ReadLength d :=
  load 8 (dmem d) (addr d lengthCell) = Some (U (W 4294967296)).

Lemma get_length b d i n Q :
  BlockRow arenaBlock b i 5 (W 0) (getLocal RAX 10) ->
  BlockRow arenaBlock b (i+5) 4 (W 0) (Bin And (Reg RAX) (Imm 1)) ->
  BlockRow arenaBlock b (i+5+4) 8 (W 0) (Mov64 (Reg RAX) (RM (Mem lengthCell))) ->
  BlockImage arenaBlock b (dmem d) -> NameSlot d 10 (W 0) ->
  (forall h, ReadLength (lengthTier d h) /\
    resume n Q (State (lengthAcc d h) (romNameOffset b (i+5+4+8)))) ->
  resume (3+n) Q (State d (romNameOffset b i)).
Proof.
  intros LocalRow MaskRow ReadRow Image Tier Next.
  eapply (get_slot d (W 0) LocalRow Image Tier).
  eapply (block_step (setReg d RAX (W 0)) MaskRow Image).
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro aux.
  rewrite writeReg64. cbn [All].
  pose (h := fromResult (W 0) false aux false). destruct (Next h) as [Read Tail].
  exact (get_mem (lengthTier d h) (W 4294967296) ReadRow Image Read Tail).
Qed.

Definition offsetTest d h := cmpAcc (lengthAcc d h) (W 0).
Definition available d h := setReg (offsetTest d h) RAX (W 4294967296).
Definition sizeTest d h := cmpAcc (available d h) (W 2).

Local Lemma test_capacity b d (Q : state -> Prop) :
  BlockImage arenaBlock b (dmem d) -> NameSlot d 7 (W 2) ->
  regs d RAX = W 4294967296 ->
  Q (State (cmpAcc d (W 2)) (romNameOffset b 589)) ->
  resume 2 Q (State d (romNameOffset b 572)).
Proof.
  intros Image Size Len Next.
  assert (Pass : test CAE (status (cmpAcc d (W 2))) = true).
  { change (test CAE (subFlags (regs d RAX) (W 2) (sub (regs d RAX) (W 2))) = true).
    rewrite Len, cmp_unsigned_above_equal. reflexivity. }
  eapply (cmp_slot d (W 2) (op_572 b) Image Size).
  exact (take (n:=0%nat) (Q:=Q) (cmpAcc d (W 2)) (op_577 b) Image Pass
    (finish_now Q _ Next)).
Qed.

Lemma check_size b d Q :
  BlockImage arenaBlock b (dmem d) -> NameSlot d 10 (W 0) ->
  NameSlot d 11 (W 0) -> NameSlot d 7 (W 2) ->
  (forall h, ReadLength (lengthTier d h) /\ Q (State (sizeTest d h) (romNameOffset b 589))) ->
  resume 6 Q (State d (romNameOffset b 550)).
Proof.
  intros Image Tier Index Size Next.
  eapply (get_length b d 550 3 Q (op_550 b) (op_555 b) (op_559 b) Image Tier).
  intro h. split; [exact (proj1 (Next h))|].
  eapply (block_step (lengthAcc d h) (op_567 b) Image).
  cbn [interp]. rewrite memory_operand. apply readMem_wp. exists (U (W 0)).
  split; [exact (slot_value Index)|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  exact (test_capacity b (available d h) Q Image Size eq_refl (proj2 (Next h))).
Qed.

Lemma check_offset b d Q :
  BlockImage arenaBlock b (dmem d) -> NameSlot d 10 (W 0) ->
  NameSlot d 11 (W 0) -> NameSlot d 7 (W 2) ->
  (forall h, ReadLength (lengthTier d h) /\
    forall j, ReadLength (lengthTier (offsetTest d h) j) /\
      Q (State (sizeTest (offsetTest d h) j) (romNameOffset b 589))) ->
  resume 11 Q (State d (romNameOffset b 516)).
Proof.
  intros Image Tier Index Size Next.
  eapply (get_length b d 516 8 Q (op_516 b) (op_521 b) (op_525 b) Image Tier).
  intro h. split; [exact (proj1 (Next h))|].
  eapply (cmp_slot (lengthAcc d h) (W 0) (op_533 b) Image Index).
  assert (Pass : test CAE (status (offsetTest d h)) = true).
  { change (test CAE (subFlags (W 4294967296) (W 0) (sub (W 4294967296) (W 0))) = true).
    rewrite cmp_unsigned_above_equal. reflexivity. }
  eapply (take (offsetTest d h) (op_538 b) Image Pass).
  exact (check_size b (offsetTest d h) Q Image Tier Index Size (proj2 (Next h))).
Qed.

End X64RomArenaSteps.
