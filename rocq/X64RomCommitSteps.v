(** Eight instructions from the loop exit to the next fuel test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinStart
  X64NanonPushMemory X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps
  X64NanonResumeNumeric X64RomCommitBytes AguaLCompilerLeaf.
Import X64Words X64 X64Memory X64CheckAPinStart
  X64NanonPushMemory X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps
  X64NanonResumeNumeric X64RomCommitBytes AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCommitSteps.
Local Opaque resume X64.store load.

Definition summed d := addAcc (setReg d RAX (W 0)) (W 2).
Definition committed G d := heapWrite G (summed d) 1 0 (W 2).
Definition spilled G d := pinWrite (setReg (committed G d) RAX (W 0)) 40 (W 0).
Definition argsReady d := setReg (setReg (setReg d RDI (W 0)) R8 (W 0)) R9 (W 2).

Lemma cursor_write b G d n Q :
  BlockImage commitBlock b (dmem d) ->
  addr d (slot R15 43072) = cell G 1 0 -> regs d RAX = W 2 ->
  (exists old, load 8 (dmem d) (cell G 1 0) = Some old) ->
  resume n Q (State (heapWrite G d 1 0 (W 2)) (romNameOffset b 766)) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b 759)).
Proof.
  intros Image Addr Sum Own Next. eapply (block_step d (op_759 b) Image).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite Addr, Sum. apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma write_and_spill b G d n Q :
  BlockImage commitBlock b (dmem d) -> NameSlot d 8 (W 0) -> NameSlot d 7 (W 2) ->
  addr d (slot R15 43072) = cell G 1 0 ->
  (exists old, load 8 (dmem d) (cell G 1 0) = Some old) ->
  BlockImage commitBlock b (dmem (committed G d)) -> NameSlot (committed G d) 8 (W 0) ->
  (exists old, load 8 (dmem (committed G d)) (offset (regs d RSP) 40) = Some old) ->
  resume n Q (State (spilled G d) (romNameOffset b 776)) ->
  resume (5+n) Q (State d (romNameOffset b 749)).
Proof.
  intros Image Cursor Size Addr Own Updated Read LocalOwn Next.
  eapply (get_slot d (W 0) (op_749 b) Image Cursor).
  eapply (sum_slot (setReg d RAX (W 0)) (W 2) (op_754 b) Image Size).
  eapply (cursor_write b G (summed d) _ Q Image Addr (add_zero (W 2)) Own).
  eapply (get_slot (committed G d) (W 0) (op_766 b) Updated Read).
  exact (set_slot (setReg (committed G d) RAX (W 0)) (W 0) (op_771 b) Updated eq_refl LocalOwn Next).
Qed.

Lemma prepare_args b d n Q :
  BlockImage commitBlock b (dmem d) ->
  NameSlot d 2 (W 0) -> NameSlot d 5 (W 0) -> NameSlot d 4 (W 2) ->
  resume n Q (State (argsReady d) (romNameOffset b 791)) ->
  resume (3+n) Q (State d (romNameOffset b 776)).
Proof.
  intros Image Handle Pointer Size Next.
  eapply (get_slot d (W 0) (op_776 b) Image Handle).
  eapply (get_slot (setReg d RDI (W 0)) (W 0) (op_781 b) Image Pointer).
  exact (get_slot (setReg (setReg d RDI (W 0)) R8 (W 0)) (W 2) (op_786 b) Image Size Next).
Qed.
End X64RomCommitSteps.
