(** Current-memory decoding for the first rom_names_to CALL and both tag branches.
    All displacements use the actual instruction PC and width. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  X64InternEntryBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64ReaderNumericStep AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  X64InternEntryBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64ReaderNumericStep AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericBytes.
Local Opaque numericExecute.

Definition romNamesTick b s := execute (romNamesExecutable b (dmem (machine s))) s.
Definition RomNamesPath b := ReaderPath (romNamesTick b) b.
Definition rom_names_post_bits b := drive_post (romNamesTick b) (romNamesRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition RomNamesCode b i width op :=
  (i < 166)%nat /\ RomNamesEncoding b i width op /\
  ReaderCode (romNamesLabels b) (romNamesOffset b i) (romNamesPiece i width) width op.

Lemma paired_rom_names_step b n Q d i width op :
  RomNamesCode b i width op -> RomNamesImage b (dmem d) ->
  All (RomNamesPath b n Q)
    (interp (romNamesLabels b) (romNamesOffset b (i+width)) op d
      (fun t => Done (State t (romNamesOffset b (i+width)))) (fun a t => Done (State t a))) ->
  RomNamesPath b (Datatypes.S n) Q (State d (romNamesOffset b i)).
Proof.
  intros [I [Encoding Full]] Image Next.
  pose proof (rom_names_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply reader_step with (next := romNamesOffset b (i+width)) (op := op)
    (symbols := romNamesLabels b) (width := width) (xs := romNamesPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact Next].
  - intros [Low High]. unfold InReader. rewrite rom_names_address, U_W, Z.mod_small by lia. lia.
  - unfold romNamesOffset. apply offset_add.
  - unfold romNamesTick, execute, romNamesExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma rom_names_transferred b i width f name delta :
  romNamesTransfer b (romNamesOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (romNamesOffset b i) width) (W delta)) (romNamesLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold romNamesTransfer. intro H.
  exact (@eq_ind_r word (W (U (romNamesOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (romNamesLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (romNamesOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (romNamesOffset b i) width delta)).
Qed.

Lemma rom_names_code_0 b : RomNamesCode b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_0 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_3 b : RomNamesCode b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_3 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_7 b : RomNamesCode b 7 4 (Cmp (Reg RAX) (Imm 48)).
Proof.
  split; [lia|]. split; [exact (rom_names_op_7 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_11 b : RomNamesCode b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (rom_names_op_11 b)|].
  apply exact_code.
  exact (rom_names_transferred b 11 6 (JumpIf CB) "ca_exhausted" (-673907)
    (rom_names_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-673907) eq_refl)).
Qed.

Lemma rom_names_code_17 b : RomNamesCode b 17 4 (Bin Sub (Reg RSP) (Imm 40)).
Proof.
  split; [lia|]. split; [exact (rom_names_op_17 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_21 b : RomNamesCode b 21 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_21 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_25 b : RomNamesCode b 25 5 (Mov64 (Mem (slot RSP 8)) (RM (Reg R8))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_25 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_30 b : RomNamesCode b 30 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg R9))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_30 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_35 b : RomNamesCode b 35 6 (Cmp (Mem (slot RSP 8)) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (rom_names_op_35 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_41 b : RomNamesCode b 41 2 (JumpIf CNE ".Lca_rom_names_to_1E").
Proof.
  split; [lia|]. split; [exact (rom_names_op_41 b)|].
  apply exact_code.
  exact (rom_names_transferred b 41 2 (JumpIf CNE) ".Lca_rom_names_to_1E" 8
    (rom_names_local b 41 2 (JumpIf CNE) ".Lca_rom_names_to_1E" 8 51 eq_refl eq_refl)).
Qed.

Lemma rom_names_code_51 b : RomNamesCode b 51 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof.
  split; [lia|]. split; [exact (rom_names_op_51 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_55 b : RomNamesCode b 55 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (rom_names_op_55 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_names_code_59 b : RomNamesCode b 59 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (rom_names_op_59 b)|].
  apply exact_code.
  exact (rom_names_transferred b 59 6 (JumpIf CB) "ca_exhausted" (-673955)
    (rom_names_transfer b 59 6 (JumpIf CB) "ca_exhausted" (-673955) eq_refl)).
Qed.

Lemma rom_names_code_65 b : RomNamesCode b 65 5 (Call "ca_f_rom_name").
Proof.
  split; [lia|]. split; [exact (rom_names_op_65 b)|].
  apply exact_code.
  exact (rom_names_transferred b 65 5 Call "ca_f_rom_name" (-1023)
    (rom_names_transfer b 65 5 Call "ca_f_rom_name" (-1023) eq_refl)).
Qed.

Definition romNameTick b s := execute (romNameExecutable b (dmem (machine s))) s.
Definition RomNamePath b := ReaderPath (romNameTick b) b.
Definition rom_name_post_bits b := drive_post (romNameTick b) (romNameRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition RomNameCode b i width op :=
  (i < 148)%nat /\ RomNameEncoding b i width op /\
  ReaderCode (romNameLabels b) (romNameOffset b i) (romNamePiece i width) width op.

Lemma paired_rom_name_step b n Q d i width op :
  RomNameCode b i width op -> RomNameImage b (dmem d) ->
  All (RomNamePath b n Q)
    (interp (romNameLabels b) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width)))) (fun a t => Done (State t a))) ->
  RomNamePath b (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros [I [Encoding Full]] Image Next.
  pose proof (rom_name_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply reader_step with (next := romNameOffset b (i+width)) (op := op)
    (symbols := romNameLabels b) (width := width) (xs := romNamePiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact Next].
  - intros [Low High]. unfold InReader. rewrite rom_name_address, U_W, Z.mod_small by lia. lia.
  - unfold romNameOffset. apply offset_add.
  - unfold romNameTick, execute, romNameExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma rom_name_transferred b i width f name delta :
  romNameTransfer b (romNameOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (romNameOffset b i) width) (W delta)) (romNameLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold romNameTransfer. intro H.
  exact (@eq_ind_r word (W (U (romNameOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (romNameLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (romNameOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (romNameOffset b i) width delta)).
Qed.

Lemma rom_name_code_0 b : RomNameCode b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_0 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_3 b : RomNameCode b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_3 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_7 b : RomNameCode b 7 4 (Cmp (Reg RAX) (Imm 120)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_7 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_11 b : RomNameCode b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (rom_name_op_11 b)|].
  apply exact_code.
  exact (rom_name_transferred b 11 6 (JumpIf CB) "ca_exhausted" (-672954)
    (rom_name_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-672954) eq_refl)).
Qed.

Lemma rom_name_code_17 b : RomNameCode b 17 4 (Bin Sub (Reg RSP) (Imm 112)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_17 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_21 b : RomNameCode b 21 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_21 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_25 b : RomNameCode b 25 4 (Mov64 (Reg RAX) (RM (Mem (slot RSP 0)))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_25 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_29 b : RomNameCode b 29 7 (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_29 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_36 b : RomNameCode b 36 6 (JumpIf CAE "ca_error").
Proof.
  split; [lia|]. split; [exact (rom_name_op_36 b)|].
  apply exact_code.
  exact (rom_name_transferred b 36 6 (JumpIf CAE) "ca_error" (-672970)
    (rom_name_transfer b 36 6 (JumpIf CAE) "ca_error" (-672970) eq_refl)).
Qed.

Lemma rom_name_code_42 b : RomNameCode b 42 4 (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_42 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_46 b : RomNameCode b 46 5 (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_46 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_51 b : RomNameCode b 51 5 (Mov64 (Mem (slot RSP 8)) (RM (Reg RAX))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_51 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_56 b : RomNameCode b 56 6 (Cmp (Mem (slot RSP 8)) (Imm 0)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_56 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_62 b : RomNameCode b 62 2 (JumpIf CNE ".Lca_rom_name_21E").
Proof.
  split; [lia|]. split; [exact (rom_name_op_62 b)|].
  apply exact_code.
  exact (rom_name_transferred b 62 2 (JumpIf CNE) ".Lca_rom_name_21E" 61
    (rom_name_local b 62 2 (JumpIf CNE) ".Lca_rom_name_21E" 61 125 eq_refl eq_refl)).
Qed.

Lemma rom_name_code_64 b : RomNameCode b 64 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_64 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_68 b : RomNameCode b 68 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (rom_name_op_68 b)|].
  apply exact_code.
  exact (rom_name_transferred b 68 6 (JumpIf CB) "ca_exhausted" (-673011)
    (rom_name_transfer b 68 6 (JumpIf CB) "ca_exhausted" (-673011) eq_refl)).
Qed.

Lemma rom_name_code_74 b : RomNameCode b 74 5 (Call "ca_f_intern_nanon").
Proof.
  split; [lia|]. split; [exact (rom_name_op_74 b)|].
  apply exact_code.
  exact (rom_name_transferred b 74 5 Call "ca_f_intern_nanon" (-313810)
    (rom_name_transfer b 74 5 Call "ca_f_intern_nanon" (-313810) eq_refl)).
Qed.

Lemma rom_name_code_125 b : RomNameCode b 125 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof.
  split; [lia|]. split; [exact (rom_name_op_125 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_129 b : RomNameCode b 129 4 (Bin Add (Reg RDI) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_129 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_133 b : RomNameCode b 133 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  split; [lia|]. split; [exact (rom_name_op_133 b)|].
  apply exact_code. reflexivity.
Qed.

Lemma rom_name_code_137 b : RomNameCode b 137 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [lia|]. split; [exact (rom_name_op_137 b)|].
  apply exact_code.
  exact (rom_name_transferred b 137 6 (JumpIf CB) "ca_exhausted" (-673080)
    (rom_name_transfer b 137 6 (JumpIf CB) "ca_exhausted" (-673080) eq_refl)).
Qed.

Lemma rom_name_code_143 b : RomNameCode b 143 5 (Call "ca_f_rom_name").
Proof.
  split; [lia|]. split; [exact (rom_name_op_143 b)|].
  apply exact_code.
  exact (rom_name_transferred b 143 5 Call "ca_f_rom_name" (-148)
    (rom_name_transfer b 143 5 Call "ca_f_rom_name" (-148) eq_refl)).
Qed.

End X64ReaderNumericBytes.
