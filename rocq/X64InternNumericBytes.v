(** From RET of presize_tables through the CALL of rom_names_to.
    These two adjacent path segments preserve all remaining choices.
    Check each branch relative to its actual location and slide. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64InternCallBytes X64InternEntryBytes X64DecodeChecker X64SizedImage
  X64GuardNumericBytes X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64InternCallBytes X64InternEntryBytes X64DecodeChecker X64SizedImage
  X64GuardNumericBytes X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternNumericBytes.

Local Ltac checked_code enc := split; [lia|split; [exact enc|split; [|intro d]]].
Local Ltac checked_read :=
  unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I.
Local Ltac checked_write :=
  unfold EffectAt; cbn [interp readOp readRM writeRM]; apply stable_write.

Definition internTick b s := execute (internExecutable b (dmem (machine s))) s.
Definition InternPath b := Lockstep (internTick b) b.
Definition intern_post_bits b := drive_post (internTick b) (internRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition InternCode b i width op :=
  (i < 20)%nat /\ InternEncoding b i width op /\
  decodeAt (internLabels b) (targetName op) (internOffset b i) (internPiece i width) =
    Some (op,width) /\
  forall d, Fixed (EffectAt (internLabels b) (internOffset b i) (internOffset b (i+width)) op d).

Lemma intern_pair_step b n Q d i width op :
  InternCode b i width op -> PinFits b -> InternImage b (dmem d) ->
  All (InternPath b n Q)
    (interp (internLabels b) (internOffset b (i+width)) op d
      (fun t => Done (State t (internOffset b (i+width)))) (fun a t => Done (State t a))) ->
  InternPath b (Datatypes.S n) Q (State d (internOffset b i)).
Proof.
  intros [I [Encoding [Full Stable]]] [Lo Hi] Image Next.
  pose proof (intern_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply locked_step with (next := internOffset b (i+width)) (op := op)
    (symbols := internLabels b) (width := width) (xs := internPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact (Stable d)|exact Next].
  - unfold InText. rewrite intern_address, U_W, Z.mod_small by lia. lia.
  - unfold internOffset. apply offset_add.
  - unfold internTick, execute, internExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma intern_transferred b i width f name delta :
  internTransfer b (internOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (internOffset b i) width) (W delta)) (internLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold internTransfer. intro H.
  exact (@eq_ind_r word (W (U (internOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (internLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (internOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (internOffset b i) width delta)).
Qed.

Lemma intern_code_0 b : InternCode b 0 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof.
  checked_code (intern_op_0 b).
  - reflexivity.
  - checked_write.
Qed.

Lemma intern_code_5 b : InternCode b 5 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  checked_code (intern_op_5 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_code_9 b : InternCode b 9 6 (JumpIf CB "ca_exhausted").
Proof.
  checked_code (intern_op_9 b).
  - exact (intern_transferred b 9 6 (JumpIf CB) "ca_exhausted" (-81103)
      (intern_transfer b 9 6 (JumpIf CB) "ca_exhausted" (-81103) eq_refl)).
  - apply stable_branch.
Qed.

Lemma intern_code_15 b : InternCode b 15 5 (Call "ca_f_intern_reserved_pins").
Proof.
  checked_code (intern_op_15 b).
  - exact (intern_transferred b 15 5 Call "ca_f_intern_reserved_pins" 280610
      (intern_transfer b 15 5 Call "ca_f_intern_reserved_pins" 280610 eq_refl)).
  - checked_write.
Qed.

Definition internEntryTick b s := execute (internEntryExecutable b (dmem (machine s))) s.
Definition InternEntryPath b := Lockstep (internEntryTick b) b.
Definition intern_entry_post_bits b := drive_post (internEntryTick b) (internEntryRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition InternEntryCode b i width op :=
  (i < 71)%nat /\ InternEntryEncoding b i width op /\
  decodeAt (internEntryLabels b) (targetName op) (internEntryOffset b i) (internEntryPiece i width) =
    Some (op,width) /\
  forall d, Fixed (EffectAt (internEntryLabels b) (internEntryOffset b i) (internEntryOffset b (i+width)) op d).

Lemma intern_entry_pair_step b n Q d i width op :
  InternEntryCode b i width op -> InternEntryFits b -> InternEntryImage b (dmem d) ->
  All (InternEntryPath b n Q)
    (interp (internEntryLabels b) (internEntryOffset b (i+width)) op d
      (fun t => Done (State t (internEntryOffset b (i+width)))) (fun a t => Done (State t a))) ->
  InternEntryPath b (Datatypes.S n) Q (State d (internEntryOffset b i)).
Proof.
  intros [I [Encoding [Full Stable]]] [Lo Hi] Image Next.
  pose proof (intern_entry_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply locked_step with (next := internEntryOffset b (i+width)) (op := op)
    (symbols := internEntryLabels b) (width := width) (xs := internEntryPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact (Stable d)|exact Next].
  - unfold InText. rewrite intern_entry_address, U_W, Z.mod_small by lia. lia.
  - unfold internEntryOffset. apply offset_add.
  - unfold internEntryTick, execute, internEntryExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma intern_entry_transferred b i width f name delta :
  internEntryTransfer b (internEntryOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (internEntryOffset b i) width) (W delta)) (internEntryLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold internEntryTransfer. intro H.
  exact (@eq_ind_r word (W (U (internEntryOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (internEntryLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (internEntryOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (internEntryOffset b i) width delta)).
Qed.

Lemma intern_entry_code_0 b : InternEntryCode b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof.
  checked_code (intern_entry_op_0 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_3 b : InternEntryCode b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof.
  checked_code (intern_entry_op_3 b).
  - reflexivity.
  - checked_read.
Qed.

Lemma intern_entry_code_7 b : InternEntryCode b 7 4 (Cmp (Reg RAX) (Imm 48)).
Proof.
  checked_code (intern_entry_op_7 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_11 b : InternEntryCode b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  checked_code (intern_entry_op_11 b).
  - exact (intern_entry_transferred b 11 6 (JumpIf CB) "ca_exhausted" (-361735)
      (intern_entry_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-361735) eq_refl)).
  - apply stable_branch.
Qed.

Lemma intern_entry_code_17 b : InternEntryCode b 17 4 (Bin Sub (Reg RSP) (Imm 40)).
Proof.
  checked_code (intern_entry_op_17 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_21 b : InternEntryCode b 21 8 (Cmp (Mem (slot R15 2584)) (Imm 71)).
Proof.
  checked_code (intern_entry_op_21 b).
  - reflexivity.
  - checked_read.
Qed.

Lemma intern_entry_code_29 b : InternEntryCode b 29 6 (JumpIf CB "ca_error").
Proof.
  checked_code (intern_entry_op_29 b).
  - exact (intern_entry_transferred b 29 6 (JumpIf CB) "ca_error" (-361744)
      (intern_entry_transfer b 29 6 (JumpIf CB) "ca_error" (-361744) eq_refl)).
  - apply stable_branch.
Qed.

Lemma intern_entry_code_35 b : InternEntryCode b 35 7 (Mov64 (Reg RDI) (Imm 0)).
Proof.
  checked_code (intern_entry_op_35 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_42 b : InternEntryCode b 42 7 (Mov64 (Reg R8) (Imm 51)).
Proof.
  checked_code (intern_entry_op_42 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_49 b : InternEntryCode b 49 7 (Mov64 (Reg R9) (Imm 1)).
Proof.
  checked_code (intern_entry_op_49 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_56 b : InternEntryCode b 56 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  checked_code (intern_entry_op_56 b).
  - reflexivity.
  - exact I.
Qed.

Lemma intern_entry_code_60 b : InternEntryCode b 60 6 (JumpIf CB "ca_exhausted").
Proof.
  checked_code (intern_entry_op_60 b).
  - exact (intern_entry_transferred b 60 6 (JumpIf CB) "ca_exhausted" (-361784)
      (intern_entry_transfer b 60 6 (JumpIf CB) "ca_exhausted" (-361784) eq_refl)).
  - apply stable_branch.
Qed.

Lemma intern_entry_code_66 b : InternEntryCode b 66 5 (Call "ca_f_rom_names_to").
Proof.
  checked_code (intern_entry_op_66 b).
  - exact (intern_entry_transferred b 66 5 Call "ca_f_rom_names_to" 312101
      (intern_entry_transfer b 66 5 Call "ca_f_rom_names_to" 312101 eq_refl)).
  - checked_write.
Qed.

End X64InternNumericBytes.
