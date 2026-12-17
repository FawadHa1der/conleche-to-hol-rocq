(** The returned handle reaches the common rom_name epilogue by a short
    jump. Obtain both disjoint slices directly from the retained text. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckAPinBytes X64CheckModeBytes X64RomNameBytes X64RomBlock X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerGroup036 X64CheckerLink
  X64RomMappedChunk X64InternalImage AguaLCheckerImage.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64CheckAPinBytes
  X64CheckModeBytes X64RomNameBytes X64RomBlock X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk X64InternalImage
  AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomEqBytes.
Local Opaque checkerText.

Definition resultBlock := MkBlock 806 [
  72;137;68;36;16;
  72;184;0;0;0;0;1;0;0;0;
  72;59;68;36;16;
  15;134;32;184;245;255;
  72;139;124;36;24;
  72;131;199;8;
  72;3;124;36;32;
  72;139;68;36;16;
  235;95].
Definition releaseBlock := MkBlock 948 [72;131;196;112;195].

Lemma op_806 b : BlockRow resultBlock b 806 5 (W 0) (putLocal 2 RAX).
Proof. row_literal. Qed.
Lemma op_811 b : BlockRow resultBlock b 811 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. row_literal. Qed.
Lemma op_821 b : BlockRow resultBlock b 821 5 (W 0) (cmpLocal 2).
Proof. row_literal. Qed.
Lemma op_826 b : BlockRow resultBlock b 826 6 (pinErrorPC b) (JumpIf CBE EmptyString).
Proof. row_relative constr:((-673760)%Z). Qed.
Lemma op_832 b : BlockRow resultBlock b 832 5 (W 0) (getLocal RDI 3).
Proof. row_literal. Qed.
Lemma op_837 b : BlockRow resultBlock b 837 4 (W 0) (Bin Add (Reg RDI) (Imm 8)).
Proof. row_literal. Qed.
Lemma op_841 b : BlockRow resultBlock b 841 5 (W 0)
    (Bin Add (Reg RDI) (RM (Mem (localAddr 4)))).
Proof. row_literal. Qed.
Lemma op_846 b : BlockRow resultBlock b 846 5 (W 0) (getLocal RAX 2).
Proof. row_literal. Qed.
Lemma op_851 b : BlockRow resultBlock b 851 2 (romNameOffset b 948) (Jump EmptyString).
Proof. row_relative constr:(95%Z). Qed.
Lemma op_948 b : BlockRow releaseBlock b 948 4 (W 0) (Bin Add (Reg RSP) (Imm 112)).
Proof. row_literal. Qed.
Lemma op_952 b : BlockRow releaseBlock b 952 1 (W 0) Ret.
Proof. row_literal. Qed.

Lemma result_piece :
  firstn 47 (skipn 846 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets resultBlock).
Proof.
  change (firstn 47 (skipn 846 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets resultBlock)).
  vm_compute. reflexivity.
Qed.

Lemma release_piece :
  firstn 5 (skipn 988 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets releaseBlock).
Proof.
  change (firstn 5 (skipn 988 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets releaseBlock)).
  vm_compute. reflexivity.
Qed.

Lemma result_images b m :
  0 <= b -> 2633170 + b < wordModulus -> LoadedImage (checkerImage b) m ->
  BlockImage resultBlock b m /\ BlockImage releaseBlock b m.
Proof.
  intros Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (chunk_loaded b m Text) as Chunk. split.
  - pose proof (subpiece_loaded _ _ _ 846 47 Chunk) as Piece.
    assert (At : offset (W (2436435+b)) 846 = romNameOffset b 806).
    { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
      change (2436435 + b + 846 = b + 2436475 + 806). lia. }
    rewrite At, result_piece in Piece. exact Piece.
  - pose proof (subpiece_loaded _ _ _ 988 5 Chunk) as Piece.
    assert (At : offset (W (2436435+b)) 988 = romNameOffset b 948).
    { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
      change (2436435 + b + 988 = b + 2436475 + 948). lia. }
    rewrite At, release_piece in Piece. exact Piece.
Qed.

End X64RomEqBytes.
Print Assumptions X64RomEqBytes.result_images X64RomEqBytes.op_826 X64RomEqBytes.op_851.
