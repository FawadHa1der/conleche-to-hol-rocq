(** ca_f_rom_names_to +70..+153, checker.s lines 181254-181270.
    ELF file [0x25217a,0x2521ce), PIE VA [0x25317a,0x2531ce).
    SHA256 3b783d8bf80375082f01bbff0280ee9f2df9363300f9194b69c63077415d5129.
    Reuse the 166 literal bytes of romNamesBytes. The numeric block
    rules address rows relative to rom_name, 953 bytes before this entry. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckerCallBytes X64CheckAPinBytes X64CheckModeBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNameBytes X64RomBlock X64RomBlockOps X64RomChildBytes
  X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerGroup036 X64CheckerLink
  X64RomMappedChunk X64InternalImage AguaLCompilerLeaf AguaLCheckerImage.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64CheckerCallBytes
  X64CheckAPinBytes X64CheckModeBytes X64InternEntryBytes X64RomNamesBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps X64CodeOverlay X64TextImage
  X64LinkedBlocks X64RomMappedChunk X64InternalImage AguaLCompilerLeaf AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomVectorBytes.
Local Opaque checkerText.

Definition vectorBlock := MkBlock 953 romNamesBytes.
Lemma names_pc b : romNameOffset b 953 = romNamesPC b.
Proof. rewrite rom_name_address. unfold romNamesPC. f_equal. lia. Qed.
Lemma returned_pc b : romNameOffset b 1023 = afterRomNameCall b.
Proof. unfold afterRomNameCall. rewrite rom_name_address, rom_names_address. f_equal. lia. Qed.
Lemma stored_pc b : romNameOffset b 1066 = romNamesOffset b 113.
Proof. rewrite rom_name_address, rom_names_address. f_equal. lia. Qed.

Lemma op_70 b : BlockRow vectorBlock b 1023 5 (W 0) (putLocal 3 RAX).
Proof. row_literal. Qed.
Lemma op_75 b : BlockRow vectorBlock b 1028 4 (W 0) (putLocal 0 RDI).
Proof. row_literal. Qed.
Lemma op_79 b : BlockRow vectorBlock b 1032 5 (W 0) (getLocal RAX 3).
Proof. row_literal. Qed.
Lemma op_84 b : BlockRow vectorBlock b 1037 5 (W 0) (getLocal RCX 2).
Proof. row_literal. Qed.
Lemma op_89 b : BlockRow vectorBlock b 1042 7 (W 0)
    (Cmp (Reg RCX) (RM (Mem (slot R15 2584)))).
Proof. row_literal. Qed.
Lemma op_96 b : BlockRow vectorBlock b 1049 6 (pinErrorPC b) (JumpIf CAE EmptyString).
Proof. row_relative constr:((-673983)%Z). Qed.
Lemma op_102 b : BlockRow vectorBlock b 1055 7 (W 0)
    (Mov64 (Reg RDX) (RM (Mem (slot R15 1120)))).
Proof. row_literal. Qed.
Lemma op_109 b : BlockRow vectorBlock b 1062 4 (W 0)
    (Mov64 (Mem (Addr RDX (Some (RCX,Sc8)) 0)) (RM (Reg RAX))).
Proof. row_literal. Qed.
Lemma op_113 b : BlockRow vectorBlock b 1066 4 (W 0) (getLocal RDI 0).
Proof. row_literal. Qed.
Lemma op_117 b : BlockRow vectorBlock b 1070 5 (W 0) (getLocal R8 1).
Proof. row_literal. Qed.
Lemma op_122 b : BlockRow vectorBlock b 1075 4 (W 0) (Bin Sub (Reg R8) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_126 b : BlockRow vectorBlock b 1079 5 (W 0) (getLocal R9 2).
Proof. row_literal. Qed.
Lemma op_131 b : BlockRow vectorBlock b 1084 4 (W 0) (Bin Add (Reg R9) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_135 b : BlockRow vectorBlock b 1088 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_139 b : BlockRow vectorBlock b 1092 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  row_shape.
  change ((if X64Words.eqb (add (offset (romNameOffset b 1092) 6) (W (-674035))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (romNameOffset b 1092) 6) (W (-674035)) = exhaustedPC b).
  { rewrite X64RomChildBytes.displacement. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_145 b : BlockRow vectorBlock b 1098 4 (W 0) (Bin Add (Reg RSP) (Imm 40)).
Proof. row_literal. Qed.
Lemma op_149 b : BlockRow vectorBlock b 1102 5 (romNameOffset b 953) (Jump EmptyString).
Proof. row_relative constr:((-154)%Z). Qed.

Lemma vector_piece :
  firstn 166 (skipn 993 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B romNamesBytes.
Proof.
  change (firstn 166 (skipn 993 (List.concat X64CheckerBytes0362.rows)) = map B romNamesBytes).
  vm_compute. reflexivity.
Qed.

Lemma vector_image b m :
  0 <= b -> 2633170 + b < wordModulus -> LoadedImage (checkerImage b) m ->
  BlockImage vectorBlock b m.
Proof.
  intros Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 993 166 (chunk_loaded b m Text)) as Piece.
  assert (At : offset (W (2436435+b)) 993 = romNameOffset b 953).
  { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 993 = b + 2436475 + 953). lia. }
  rewrite At, vector_piece in Piece. exact Piece.
Qed.

Lemma original_image b m : BlockImage vectorBlock b m -> RomNamesImage b m.
Proof. unfold RomNamesImage. rewrite <- (names_pc b). exact (fun H => H). Qed.

End X64RomVectorBytes.
Print Assumptions X64RomVectorBytes.vector_image X64RomVectorBytes.op_96
  X64RomVectorBytes.op_109 X64RomVectorBytes.op_139 X64RomVectorBytes.op_149.
