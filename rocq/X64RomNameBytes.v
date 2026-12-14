(** First calls of ca_f_rom_name, checker.s lines 181013–181045.
    PIE VA [0x252d7b,0x252e0f), file offset 0x251d7b in the ELF pinned
    by X64DeclineBytes. SHA256 of these 148 bytes:
    e86462735c179e408a6a69f3ee312a3e29b81a24e94c9ad1ba46685e4d1c5656.
    This includes the anonymous branch's continuation and jump to +948.
    The epilogue at +948 is outside this image. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64RomNamesBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64RomNamesBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomNameBytes.

Definition romNameBytes : list Z := [
  72;137;224; 73;43;71;8; 72;131;248;120; 15;130;70;187;245;255;
  72;131;236;112; 72;137;60;36; 72;139;4;36; 73;59;135;208;5;0;0;
  15;131;54;187;245;255; 73;139;79;24; 72;15;182;4;1; 72;137;68;36;8;
  72;131;124;36;8;0; 117;61; 73;131;238;1; 15;130;13;187;245;255;
  232;46;54;251;255; 72;137;68;36;16; 72;184;0;0;0;0;1;0;0;0;
  72;59;68;36;16; 15;134;247;186;245;255; 72;139;60;36; 72;131;199;1;
  72;139;68;36;16; 233;57;3;0;0; 235;0; 72;139;60;36; 72;131;199;1;
  73;131;238;1; 15;130;200;186;245;255; 232;108;255;255;255].
Definition RomNameImage b m := BytesAt m (romNamePC b) (map B romNameBytes).
Definition romNameOffset b i := offset (romNamePC b) i.
Definition afterAnonCall b := romNameOffset b 79.
Definition afterParentCall b := romNameOffset b 148.
Definition anonPC b := W (b + 2122744).
Definition RomNameFits b := 0 <= b /\ b + 2437423 < wordModulus.

Lemma rom_name_start b : romNameOffset b 0 = romNamePC b.
Proof. apply offset_zero. Qed.
Lemma rom_name_address b i : romNameOffset b i = W (b + 2436475 + Z.of_nat i).
Proof. unfold romNameOffset, romNamePC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma rom_name_addresses b : RomNameFits b ->
  U (anonPC b) = b + 2122744 /\
  forall i, (i <= 948)%nat -> U (romNameOffset b i) = b + 2436475 + Z.of_nat i.
Proof.
  intros [Low High]. unfold anonPC. rewrite U_W.
  split; [apply Z.mod_small; lia|]. intros i Bound.
  rewrite rom_name_address, U_W. apply Z.mod_small; lia.
Qed.
Lemma rom_name_fits b : RomNamesFits b -> RomNameFits b.
Proof. unfold RomNamesFits, RomNameFits. lia. Qed.

Definition romNameLabels b name :=
  if String.eqb name ".Lca_rom_name_21E" then romNameOffset b 125
  else if String.eqb name ".Lca_rom_name_21X" then romNameOffset b 125
  else if String.eqb name ".Lca_rom_name_0R" then romNameOffset b 948
  else if String.eqb name "ca_f_rom_name" then romNamePC b
  else if String.eqb name "ca_f_intern_nanon" then anonPC b
  else if String.eqb name "ca_error" then pinErrorPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b
  else W 0.
Definition romNameTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (romNameLabels b name)
  then Some (op name,width) else None.

(** Reuse the traversal decoder for the common stack, fuel and register
    operations. The two CALL encodings use different signed displacements
    and must each yield the concrete label address from the current PC. *)
Definition decodeRomName b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      romNameTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 73 :: 59 :: 135 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 15 :: 131 :: a :: c :: d :: e :: _ =>
      romNameTransfer b p 6 (JumpIf CAE) "ca_error" (modeDisp32 a c d e)
  | 73 :: 139 :: 79 :: disp :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (slot R15 (signExtend8 disp)))),4%nat)
  | 72 :: 15 :: 182 :: 4 :: 1 :: _ =>
      Some (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0),5%nat)
  | 117 :: disp :: _ =>
      romNameTransfer b p 2 (JumpIf CNE) ".Lca_rom_name_21E" (signExtend8 disp)
  | 232 :: a :: c :: d :: e :: _ =>
      let delta := modeDisp32 a c d e in
      romNameTransfer b p 5 Call
        (if Z.eqb delta (-148) then "ca_f_rom_name" else "ca_f_intern_nanon") delta
  | 72 :: 184 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg RAX) (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])),10%nat)
  | 72 :: 59 :: 68 :: 36 :: disp :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 15 :: 134 :: a :: c :: d :: e :: _ =>
      romNameTransfer b p 6 (JumpIf CBE) "ca_error" (modeDisp32 a c d e)
  | 72 :: 131 :: 199 :: imm :: _ =>
      Some (Bin Add (Reg RDI) (Imm (signExtend8 imm)),4%nat)
  | 233 :: a :: c :: d :: e :: _ =>
      romNameTransfer b p 5 Jump ".Lca_rom_name_0R" (modeDisp32 a c d e)
  | 235 :: disp :: _ =>
      romNameTransfer b p 2 Jump ".Lca_rom_name_21X" (signExtend8 disp)
  | _ => decodeRomNames b p xs
  end.

Definition romNameFetch b m p :=
  match decodeRomName b p (currentBytes m p 10) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition romNameExecutable b m := Executable (romNameLabels b) (romNameFetch b m).
Fixpoint romNameRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (romNameRun b k Q)
      (execute (romNameExecutable b (dmem (machine s))) s)
  end.

Definition romNamePiece i width := firstn width (skipn i (map B romNameBytes)).
Definition RomNameEncoding b i width op :=
  List.length (romNamePiece i width) = width /\ (width <= 10)%nat /\
  forall rest, decodeRomName b (romNameOffset b i) (romNamePiece i width ++ rest) =
    Some (op,width).
Lemma rom_name_fetch b m i width op :
  RomNameEncoding b i width op -> RomNameImage b m ->
  romNameFetch b m (romNameOffset b i) = Some (op,romNameOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (romNameOffset b i) (romNamePiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold romNameFetch. rewrite Window, Decode. unfold romNameOffset. now rewrite offset_add.
Qed.
Lemma rom_name_step b n Q d i width op :
  RomNameEncoding b i width op -> RomNameImage b (dmem d) ->
  All (romNameRun b n Q)
    (interp (romNameLabels b) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width)))) (fun a t => Done (State t a))) ->
  romNameRun b (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Decode Image Next. cbn [romNameRun]. unfold execute, romNameExecutable.
  cbn [fetch machine pc]. rewrite (rom_name_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma rom_name_relative b i n delta :
  W (U (romNameOffset b i) + n + delta) =
    W (b + (2436475 + Z.of_nat i + n + delta)).
Proof.
  rewrite rom_name_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2436475 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma rom_name_transfer b i width op name delta :
  W (b + (2436475 + Z.of_nat i + Z.of_nat width + delta)) = romNameLabels b name ->
  romNameTransfer b (romNameOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold romNameTransfer. now rewrite rom_name_relative, At, eqb_refl. Qed.
Lemma rom_name_local b i width op name delta k :
  romNameLabels b name = romNameOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  romNameTransfer b (romNameOffset b i) width op name delta = Some (op name,width).
Proof. intros Label Target. apply rom_name_transfer. rewrite Label, rom_name_address. f_equal. lia. Qed.

Local Ltac rom_name_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac rom_name_literal := rom_name_prefix; reflexivity.
Lemma rom_name_op_0 b : RomNameEncoding b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_3 b : RomNameEncoding b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_7 b : RomNameEncoding b 7 4 (Cmp (Reg RAX) (Imm 120)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_11 b : RomNameEncoding b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-672954) eq_refl).
Qed.
Lemma rom_name_op_17 b : RomNameEncoding b 17 4 (Bin Sub (Reg RSP) (Imm 112)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_21 b : RomNameEncoding b 21 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_25 b : RomNameEncoding b 25 4 (Mov64 (Reg RAX) (RM (Mem (slot RSP 0)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_29 b : RomNameEncoding b 29 7 (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_36 b : RomNameEncoding b 36 6 (JumpIf CAE "ca_error").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 36 6 (JumpIf CAE) "ca_error" (-672970) eq_refl).
Qed.
Lemma rom_name_op_42 b : RomNameEncoding b 42 4 (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_46 b : RomNameEncoding b 46 5 (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_51 b : RomNameEncoding b 51 5 (Mov64 (Mem (slot RSP 8)) (RM (Reg RAX))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_56 b : RomNameEncoding b 56 6 (Cmp (Mem (slot RSP 8)) (Imm 0)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_62 b : RomNameEncoding b 62 2 (JumpIf CNE ".Lca_rom_name_21E").
Proof.
  rom_name_prefix.
  exact (rom_name_local b 62 2 (JumpIf CNE) ".Lca_rom_name_21E" 61 125 eq_refl eq_refl).
Qed.
Lemma rom_name_op_64 b : RomNameEncoding b 64 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_68 b : RomNameEncoding b 68 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 68 6 (JumpIf CB) "ca_exhausted" (-673011) eq_refl).
Qed.
Lemma rom_name_op_74 b : RomNameEncoding b 74 5 (Call "ca_f_intern_nanon").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 74 5 Call "ca_f_intern_nanon" (-313810) eq_refl).
Qed.
Lemma rom_name_op_79 b : RomNameEncoding b 79 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_84 b : RomNameEncoding b 84 10 (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_94 b : RomNameEncoding b 94 5 (Cmp (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_99 b : RomNameEncoding b 99 6 (JumpIf CBE "ca_error").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 99 6 (JumpIf CBE) "ca_error" (-673033) eq_refl).
Qed.
Lemma rom_name_op_105 b : RomNameEncoding b 105 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_109 b : RomNameEncoding b 109 4 (Bin Add (Reg RDI) (Imm 1)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_113 b : RomNameEncoding b 113 5 (Mov64 (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_118 b : RomNameEncoding b 118 5 (Jump ".Lca_rom_name_0R").
Proof.
  rom_name_prefix.
  exact (rom_name_local b 118 5 Jump ".Lca_rom_name_0R" 825 948 eq_refl eq_refl).
Qed.
Lemma rom_name_op_123 b : RomNameEncoding b 123 2 (Jump ".Lca_rom_name_21X").
Proof.
  rom_name_prefix.
  exact (rom_name_local b 123 2 Jump ".Lca_rom_name_21X" 0 125 eq_refl eq_refl).
Qed.
Lemma rom_name_op_125 b : RomNameEncoding b 125 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_129 b : RomNameEncoding b 129 4 (Bin Add (Reg RDI) (Imm 1)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_133 b : RomNameEncoding b 133 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. rom_name_literal. Qed.
Lemma rom_name_op_137 b : RomNameEncoding b 137 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 137 6 (JumpIf CB) "ca_exhausted" (-673080) eq_refl).
Qed.
Lemma rom_name_op_143 b : RomNameEncoding b 143 5 (Call "ca_f_rom_name").
Proof.
  rom_name_prefix.
  exact (rom_name_transfer b 143 5 Call "ca_f_rom_name" (-148) eq_refl).
Qed.

End X64RomNameBytes.
Print Assumptions X64RomNameBytes.rom_name_step.
Print Assumptions X64RomNameBytes.rom_name_op_11.
Print Assumptions X64RomNameBytes.rom_name_op_36.
Print Assumptions X64RomNameBytes.rom_name_op_46.
Print Assumptions X64RomNameBytes.rom_name_op_62.
Print Assumptions X64RomNameBytes.rom_name_op_68.
Print Assumptions X64RomNameBytes.rom_name_op_74.
Print Assumptions X64RomNameBytes.rom_name_op_99.
Print Assumptions X64RomNameBytes.rom_name_op_118.
Print Assumptions X64RomNameBytes.rom_name_op_123.
Print Assumptions X64RomNameBytes.rom_name_op_137.
Print Assumptions X64RomNameBytes.rom_name_op_143.
