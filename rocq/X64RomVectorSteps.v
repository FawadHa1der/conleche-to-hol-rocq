(** Scalar execution from the returned handle to the vector write, then
    the actual fuel test and tail jump. Every instruction uses the live
    memory at its own program counter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart
  X64PresizeReads X64NanonPushMemory X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomBlock
  X64RomBlockOps X64NanonResumeNumeric X64RomVectorBytes X64RomVectorMemory
  AguaLCompilerLeaf AguaLCompilerFuel.
Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart X64PresizeReads
  X64NanonPushMemory X64CheckerCallBytes X64InternEntryBytes X64RomNamesBytes
  X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomBlock X64RomBlockOps
  X64NanonResumeNumeric X64RomVectorBytes X64RomVectorMemory
  AguaLCompilerLeaf AguaLCompilerFuel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomVectorSteps.
Local Opaque load X64.store resume.

Definition loadedIndex d := setReg (setReg d RAX (W 67108864)) RCX (W 1).
Definition checkedIndex d len :=
  setFlags (loadedIndex d) (subFlags (W 1) len (sub (W 1) len)).
Definition vectorAddress G d len := setReg (checkedIndex d len) RDX (headerBase G 128).
Definition written G d len := vectorWrite G (vectorAddress G d len).

Lemma address_index G d len :
  addr (vectorAddress G d len) (Addr RDX (Some (RCX,Sc8)) 0) = cell G 128 1.
Proof.
  change (W (U (headerBase G 128) + 0 + 8 * U (W 1)) = offset (headerBase G 128) 8).
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma write_step b G d len n Q :
  BlockImage vectorBlock b (dmem d) ->
  (exists old, load 8 (dmem d) (cell G 128 1) = Some old) ->
  resume n Q (State (written G d len) (romNameOffset b 1066)) ->
  resume (Datatypes.S n) Q (State (vectorAddress G d len) (romNameOffset b 1062)).
Proof.
  intros Image Own Next.
  eapply (block_step (vectorAddress G d len) (op_109 b) Image).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite address_index. apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma access_steps b G d len n Q :
  BlockImage vectorBlock b (dmem d) -> SavedSlots b d ->
  load 8 (dmem d) (addr d (slot R15 2584)) = Some (U len) -> 1 < U len ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)) ->
  (exists old, load 8 (dmem d) (cell G 128 1) = Some old) ->
  resume n Q (State (written G d len) (romNameOffset b 1066)) ->
  resume (6+n) Q (State d (romNameOffset b 1032)).
Proof.
  intros Image Slots Length Limit Base Own Next.
  eapply (get_slot d (W 67108864) (op_79 b) Image (sv_handle _ _ Slots)).
  eapply (get_slot (setReg d RAX (W 67108864)) (W 1) (op_84 b) Image (sv_index _ _ Slots)).
  eapply (block_step (loadedIndex d) (op_89 b) Image).
  cbn [interp]. rewrite readReg64, memory_operand. apply readMem_wp.
  exists (U len). split; [exact Length|]. rewrite W_U. cbn [All].
  assert (NoError : test CAE (status (checkedIndex d len)) = false).
  { change (test CAE (subFlags (W 1) len (sub (W 1) len)) = false).
    rewrite cmp_unsigned_above_equal.
    change (negb (1 <? U len) = false). now rewrite (proj2 (Z.ltb_lt _ _) Limit). }
  eapply (fall (checkedIndex d len) (op_96 b) Image NoError).
  eapply (get_mem (checkedIndex d len) (headerBase G 128) (op_102 b) Image Base).
  exact (write_step b G d len n Q Image Own Next).
Qed.

Lemma save_steps b d n Q :
  BlockImage vectorBlock b (dmem d) ->
  regs d RAX = W 67108864 -> regs d RDI = W 12 -> OwnedAt d 3 ->
  BlockImage vectorBlock b (dmem (savedHandle d)) -> OwnedAt (savedHandle d) 0 ->
  resume n Q (State (savedBoth d) (romNameOffset b 1032)) ->
  resume (2+n) Q (State d (afterRomNameCall b)).
Proof.
  intros Image Handle Cursor Owned Code Owned0 Next.
  rewrite <- returned_pc. eapply (set_slot d (W 67108864) (op_70 b) Image Handle Owned).
  exact (set_slot (savedHandle d) (W 12) (op_75 b) Code Cursor Owned0 Next).
Qed.

Definition newCursor d := setReg d RDI (W 12).
Definition withCount d := setReg (newCursor d) R8 (W 51).
Definition countDown d := setReg (setFlags (withCount d)
  (subFlags (W 51) (W 1) (W 50))) R8 (W 50).
Definition withIndex d := setReg (countDown d) R9 (W 1).
Definition nextArgs d := setReg (setFlags (withIndex d)
  (addFlags (W 1) (W 1) (W 2))) R9 (W 2).
Definition tested d := burned (nextArgs d).
Definition released d := namesRelease (tested d).

Lemma tail_arguments b d n Q :
  BlockImage vectorBlock b (dmem d) -> SavedSlots b d ->
  resume n Q (State (tested d) (romNameOffset b 1092)) ->
  resume (6+n) Q (State d (romNamesOffset b 113)).
Proof.
  intros Image Slots Next. rewrite <- stored_pc.
  eapply (get_slot d (W 12) (op_113 b) Image (sv_cursor _ _ Slots)).
  eapply (get_slot (newCursor d) (W 51) (op_117 b) Image (sv_count _ _ Slots)).
  eapply (block_step (withCount d) (op_122 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (get_slot (countDown d) (W 1) (op_126 b) Image (sv_index _ _ Slots)).
  eapply (block_step (withIndex d) (op_131 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (block_step (nextArgs d) (op_135 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma out_of_fuel b d n Q :
  BlockImage vectorBlock b (dmem d) -> SavedSlots b d -> U (regs d R14) = 0 ->
  resume n Q (State (tested d) (exhaustedPC b)) ->
  resume (7+n) Q (State d (romNamesOffset b 113)).
Proof.
  intros Image Slots Zero Next.
  eapply (tail_arguments b d (1+n) Q Image Slots).
  assert (Flag : test CB (status (tested d)) = true).
  { unfold tested. rewrite empty_carry. apply Z.eqb_eq. exact Zero. }
  exact (take (tested d) (op_139 b) Image Flag Next).
Qed.

Lemma tail_jump b d n Q :
  BlockImage vectorBlock b (dmem d) -> SavedSlots b d -> 0 < U (regs d R14) ->
  resume n Q (State (released d) (romNamesPC b)) ->
  resume (9+n) Q (State d (romNamesOffset b 113)).
Proof.
  intros Image Slots Positive Next.
  eapply (tail_arguments b d (3+n) Q Image Slots).
  assert (Flag : test CB (status (tested d)) = false).
  { unfold tested. rewrite empty_carry. apply Z.eqb_neq.
    change (U (regs d R14) <> 0). lia. }
  eapply (fall (tested d) (op_139 b) Image Flag).
  eapply (block_step (tested d) (op_145 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (block_step (released d) (op_149 b) Image).
  cbn [interp All]. rewrite names_pc. exact Next.
Qed.

End X64RomVectorSteps.
Print Assumptions X64RomVectorSteps.access_steps X64RomVectorSteps.out_of_fuel
  X64RomVectorSteps.tail_jump.
