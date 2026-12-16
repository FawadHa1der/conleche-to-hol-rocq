(** Materialize the return word belonging to main's caller. It
    survives all three local stores, the saved register block, the
    allocation, input and ELF installation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64ELFMapping X64MainReturnFrame AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack
  AguaLELFChecker AguaLELFWholeImage AguaLCheckerImage AguaLELFPrintRequest
  AguaLELFRequestImage.
Import X64Words X64 X64Memory X64MemoryFrames
  X64ELFMapping X64MainReturnFrame AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack
  AguaLELFChecker AguaLELFWholeImage AguaLCheckerImage AguaLELFPrintRequest
  AguaLELFRequestImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFCallerWord.

Definition place sp target d :=
  setMem d (store 8 (dmem d) (address (sp+384)) (U target)).

Lemma local_return sp target d base size mode :
  Z.of_nat (sp+392) < wordModulus ->
  Incoming sp (dmem (localFrame base size sp mode (place sp target d))) target.
Proof.
  intro Top. unfold localFrame,locals,localSP,place. cbn [dmem setMem].
  rewrite !address_offset.
  eapply store_below; [exact Top|lia|].
  eapply store_below; [exact Top|lia|].
  eapply store_below; [exact Top|lia|].
  unfold Incoming. apply load_store_word.
Qed.

Lemma prepared_return f text b value base size ip sp input mode rs d target :
  CheckerFile f text ->
  2642696+b <= Z.of_nat base -> (base+size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat -> Z.of_nat (sp+392) < wordModulus ->
  Incoming sp (dmem (caller f b value base size ip sp input mode rs
    (place sp target d))) target.
Proof.
  intros FileOK Image Region Input Top.
  set (old := place sp target d).
  pose proof (local_return sp target d base size mode Top) as LocalWord.
  fold old in LocalWord. unfold Incoming in LocalWord |- *.
  rewrite <- LocalWord. apply load_ext. intros i I. rewrite address_offset.
  change (dmem (prior f b value base size ip sp input (withFrame base size sp mode rs old))
    (address (sp+384+i)) =
    dmem (localFrame base size sp mode old) (address (sp+384+i))).
  rewrite (external_byte f text b value base size ip sp input
    (withFrame base size sp mode rs old) _ FileOK) by lia.
  rewrite buffer_outside by lia. unfold blank. rewrite address_value by lia.
  rewrite Nat2Z.id. cbv zeta.
  rewrite (proj2 (Nat.ltb_ge (sp+384+i) (base+size)) ltac:(lia)),
    (proj2 (Nat.ltb_ge (sp+384+i) (sp+8)) ltac:(lia)).
  rewrite !Bool.andb_false_r. cbn [orb dmem withFrame framed setMem].
  apply buffer_outside; [lia|right; rewrite saved_size; lia].
Qed.

Local Opaque heapBase heapSize stackPointer linked caller checkerText.
Definition startData f value input mode rs d target :=
  caller (linked (octet f)) 4194304 value heapBase heapSize inputBase
    stackPointer input mode rs (place stackPointer target d).

Theorem start_word f value input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Incoming stackPointer (dmem (startData f value input mode rs d target)) target.
Proof.
  intro Space. destruct (linked_image (octet f)) as [[Guard _] _].
  unfold startData. apply prepared_return with (text:=checkerText).
  - exact (checker_slices_at _ _ Guard).
  - rewrite heap_address. lia.
  - exact (Nat.le_refl _).
  - apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia.
  - rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia.
Qed.

End AguaLELFCallerWord.
