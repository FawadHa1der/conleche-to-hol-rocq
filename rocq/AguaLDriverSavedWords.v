(** Recover the actual ca_drv_done loads from the external byte mask
    preserved by both compiler calls. The mask contains precisely the
    saved R15 word and the saved original return address. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMask AguaLAbiLayout
  AguaLAbiDriverMask AguaLDriverRestore.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompilerLeaf AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLExternalMask AguaLAbiLayout AguaLAbiDriverMask AguaLDriverRestore.
Set Implicit Arguments.
Module AguaLDriverSavedWords.
Definition DriverWords t base saved15 target m :=
  load 8 m (address (base+abiNeed t))=Some (U saved15) /\
  load 8 m (address (base+abiNeed t+8))=Some (U target).
Theorem driver_words_frame t base saved15 target before after :
  MemoryOn (DriverSavedMask t base) before after -> DriverWords t base saved15 target before ->
  DriverWords t base saved15 target after.
Proof.
  intros Frame [Saved Target]; split.
  - rewrite <-Saved; apply load_ext; intros j J; apply (mask_same Frame).
    exists j; split; [lia|reflexivity].
  - rewrite <-Target; apply load_ext; intros j J; apply (mask_same Frame).
    exists (8+j)%nat; split; [lia|rewrite !address_offset; f_equal; lia].
Qed.
Lemma driver_save_address d base need : regs d R15=address base ->
  driverSaveAddress d (address need)=address (base+need).
Proof.
  intro Base; unfold driverSaveAddress; rewrite Base; unfold add,address.
  rewrite !U_W,W_add_mod,Z.add_comm,W_add_mod,Z.add_comm,Nat2Z.inj_add; reflexivity.
Qed.
Lemma driver_located_address d base need off : regs d R15=address base ->
  addr (driverLocated d (address need)) (slot RAX (Z.of_nat off))=address (base+need+off).
Proof.
  intro Base; unfold addr,slot; cbn [X64.base index displacement].
  change (W (U (driverSaveAddress d (address need))+Z.of_nat off+0)=address (base+need+off)).
  rewrite (@driver_save_address d base need Base),Z.add_0_r.
  unfold address; rewrite U_W,W_add_mod,!Nat2Z.inj_add; reflexivity.
Qed.
Theorem driver_located_reads t base saved15 target d : regs d R15=address base ->
  DriverWords t base saved15 target (dmem d) ->
  load 8 (dmem d) (addr (driverLocated d (address (abiNeed t))) (slot RAX 8))=Some (U target) /\
  load 8 (dmem d) (addr (driverLocated d (address (abiNeed t))) (slot RAX 0))=Some (U saved15).
Proof.
  intros Base [Saved Target]; split.
  - pose proof (@driver_located_address d base (abiNeed t) 8 Base) as At.
    change (addr (driverLocated d (address (abiNeed t))) (slot RAX 8)=address (base+abiNeed t+8)) in At.
    rewrite At; exact Target.
  - pose proof (@driver_located_address d base (abiNeed t) 0 Base) as At.
    change (addr (driverLocated d (address (abiNeed t))) (slot RAX 0)=address (base+abiNeed t+0)) in At.
    rewrite At,Nat.add_0_r; exact Saved.
Qed.
Print Assumptions driver_words_frame.
Print Assumptions driver_located_reads.
End AguaLDriverSavedWords.
