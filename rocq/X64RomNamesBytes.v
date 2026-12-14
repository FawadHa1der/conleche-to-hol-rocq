(** Complete ca_f_rom_names_to, checker.s lines 181235–181275.
    PIE VA [0x253134,0x2531da), file offset 0x252134 in the ELF pinned
    by X64DeclineBytes. SHA256 of the 166 bytes:
    e0b6d65d00b55f39b8357a420792176d2e63746c838345f522732da9595bab9c.
    The decoder includes the skipped JMP at +49 and zero MOV at +154. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternEntryBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternEntryBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomNamesBytes.

Definition romNamesBytes : list Z := [
  72;137;224; 73;43;71;8; 72;131;248;48; 15;130;141;183;245;255;
  72;131;236;40; 72;137;60;36; 76;137;68;36;8; 76;137;76;36;16;
  72;131;124;36;8;0; 117;8; 72;139;4;36; 235;112; 235;0;
  72;139;60;36; 73;131;238;1; 15;130;93;183;245;255; 232;1;252;255;255;
  72;137;68;36;24; 72;137;60;36; 72;139;68;36;24; 72;139;76;36;16;
  73;59;143;24;10;0;0; 15;131;65;183;245;255; 73;139;151;96;4;0;0;
  72;137;4;202; 72;139;60;36; 76;139;68;36;8; 73;131;232;1;
  76;139;76;36;16; 73;131;193;1; 73;131;238;1; 15;130;13;183;245;255;
  72;131;196;40; 233;102;255;255;255; 72;199;192;0;0;0;0; 72;131;196;40; 195].
Definition RomNamesImage b m := BytesAt m (romNamesPC b) (map B romNamesBytes).
Definition romNamesOffset b i := offset (romNamesPC b) i.
Definition afterRomNameCall b := romNamesOffset b 70.
Definition romNamePC b := W (b + 2436475).
Definition RomNamesFits b := 0 <= b /\ b + 2437594 < wordModulus.

Lemma rom_names_start b : romNamesOffset b 0 = romNamesPC b.
Proof. apply offset_zero. Qed.
Lemma rom_names_address b i : romNamesOffset b i = W (b + 2437428 + Z.of_nat i).
Proof. unfold romNamesOffset, romNamesPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma rom_names_addresses b : RomNamesFits b ->
  U (romNamePC b) = b + 2436475 /\
  forall i, (i <= 166)%nat -> U (romNamesOffset b i) = b + 2437428 + Z.of_nat i.
Proof.
  intros [Low High]. unfold romNamePC. rewrite U_W.
  split; [apply Z.mod_small; lia|]. intros i Bound.
  rewrite rom_names_address, U_W. apply Z.mod_small; lia.
Qed.

Definition romNamesLabels b name :=
  if String.eqb name ".Lca_rom_names_to_1E" then romNamesOffset b 51
  else if String.eqb name ".Lca_rom_names_to_1X" then romNamesOffset b 51
  else if String.eqb name ".Lca_rom_names_to_0R" then romNamesOffset b 161
  else if String.eqb name "ca_f_rom_name" then romNamePC b
  else if String.eqb name "ca_f_rom_names_to" then romNamesPC b
  else if String.eqb name "ca_error" then pinErrorPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b
  else W 0.
Definition romNamesTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (romNamesLabels b name)
  then Some (op name,width) else None.

(** Keep signed immediates and displacements, including the backward
    Jump to the function entry. Reuse the mode decoder for the initial
    stack check, stack adjustments and fuel decrement. *)
Definition decodeRomNames b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      romNamesTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 72 :: 137 :: 60 :: 36 :: _ =>
      Some (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI)),4%nat)
  | 76 :: 137 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg R8)),5%nat)
  | 76 :: 137 :: 76 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg R9)),5%nat)
  | 72 :: 131 :: 124 :: 36 :: disp :: imm :: _ =>
      Some (Cmp (Mem (slot RSP (signExtend8 disp))) (Imm (signExtend8 imm)),6%nat)
  | 117 :: disp :: _ =>
      romNamesTransfer b p 2 (JumpIf CNE) ".Lca_rom_names_to_1E" (signExtend8 disp)
  | 72 :: 139 :: 4 :: 36 :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (slot RSP 0))),4%nat)
  | 235 :: disp :: _ =>
      romNamesTransfer b p 2 Jump
        (if Z.eqb disp 112 then ".Lca_rom_names_to_0R" else ".Lca_rom_names_to_1X")
        (signExtend8 disp)
  | 72 :: 139 :: 60 :: 36 :: _ =>
      Some (Mov64 (Reg RDI) (RM (Mem (slot RSP 0))),4%nat)
  | 232 :: a :: c :: d :: e :: _ =>
      romNamesTransfer b p 5 Call "ca_f_rom_name" (modeDisp32 a c d e)
  | 72 :: 137 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg RAX)),5%nat)
  | 72 :: 139 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 72 :: 139 :: 76 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 73 :: 59 :: 143 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RCX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 15 :: 131 :: a :: c :: d :: e :: _ =>
      romNamesTransfer b p 6 (JumpIf CAE) "ca_error" (modeDisp32 a c d e)
  | 73 :: 139 :: 151 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RDX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 72 :: 137 :: 4 :: 202 :: _ =>
      Some (Mov64 (Mem (Addr RDX (Some (RCX,Sc8)) 0)) (RM (Reg RAX)),4%nat)
  | 76 :: 139 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg R8) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 73 :: 131 :: 232 :: imm :: _ =>
      Some (Bin Sub (Reg R8) (Imm (signExtend8 imm)),4%nat)
  | 76 :: 139 :: 76 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg R9) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 73 :: 131 :: 193 :: imm :: _ =>
      Some (Bin Add (Reg R9) (Imm (signExtend8 imm)),4%nat)
  | 233 :: a :: c :: d :: e :: _ =>
      romNamesTransfer b p 5 Jump "ca_f_rom_names_to" (modeDisp32 a c d e)
  | 72 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (Imm (modeDisp32 a c d e)),7%nat)
  | 195 :: _ => Some (Ret,1%nat)
  | _ => decodeCheckMode b p xs
  end.

Definition romNamesFetch b m p :=
  match decodeRomNames b p (currentBytes m p 7) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition romNamesExecutable b m := Executable (romNamesLabels b) (romNamesFetch b m).
Fixpoint romNamesRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (romNamesRun b k Q)
      (execute (romNamesExecutable b (dmem (machine s))) s)
  end.

Definition romNamesPiece i width := firstn width (skipn i (map B romNamesBytes)).
Definition RomNamesEncoding b i width op :=
  List.length (romNamesPiece i width) = width /\ (width <= 7)%nat /\
  forall rest, decodeRomNames b (romNamesOffset b i) (romNamesPiece i width ++ rest) =
    Some (op,width).
Lemma rom_names_fetch b m i width op :
  RomNamesEncoding b i width op -> RomNamesImage b m ->
  romNamesFetch b m (romNamesOffset b i) = Some (op,romNamesOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (romNamesOffset b i) (romNamesPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 7 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold romNamesFetch. rewrite Window, Decode. unfold romNamesOffset. now rewrite offset_add.
Qed.
Lemma rom_names_step b n Q d i width op :
  RomNamesEncoding b i width op -> RomNamesImage b (dmem d) ->
  All (romNamesRun b n Q)
    (interp (romNamesLabels b) (romNamesOffset b (i+width)) op d
      (fun t => Done (State t (romNamesOffset b (i+width)))) (fun a t => Done (State t a))) ->
  romNamesRun b (Datatypes.S n) Q (State d (romNamesOffset b i)).
Proof.
  intros Decode Image Next. cbn [romNamesRun]. unfold execute, romNamesExecutable.
  cbn [fetch machine pc]. rewrite (rom_names_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma rom_names_relative b i n delta :
  W (U (romNamesOffset b i) + n + delta) =
    W (b + (2437428 + Z.of_nat i + n + delta)).
Proof.
  rewrite rom_names_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2437428 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma rom_names_transfer b i width op name delta :
  W (b + (2437428 + Z.of_nat i + Z.of_nat width + delta)) = romNamesLabels b name ->
  romNamesTransfer b (romNamesOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold romNamesTransfer. now rewrite rom_names_relative, At, eqb_refl. Qed.
Lemma rom_names_local b i width op name delta k :
  romNamesLabels b name = romNamesOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  romNamesTransfer b (romNamesOffset b i) width op name delta = Some (op name,width).
Proof. intros Label Target. apply rom_names_transfer. rewrite Label, rom_names_address. f_equal. lia. Qed.

Local Ltac rom_names_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac rom_names_literal := rom_names_prefix; reflexivity.
Lemma rom_names_op_0 b : RomNamesEncoding b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_3 b : RomNamesEncoding b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_7 b : RomNamesEncoding b 7 4 (Cmp (Reg RAX) (Imm 48)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_11 b : RomNamesEncoding b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-673907) eq_refl).
Qed.
Lemma rom_names_op_17 b : RomNamesEncoding b 17 4 (Bin Sub (Reg RSP) (Imm 40)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_21 b : RomNamesEncoding b 21 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_25 b : RomNamesEncoding b 25 5 (Mov64 (Mem (slot RSP 8)) (RM (Reg R8))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_30 b : RomNamesEncoding b 30 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg R9))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_35 b : RomNamesEncoding b 35 6 (Cmp (Mem (slot RSP 8)) (Imm 0)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_41 b : RomNamesEncoding b 41 2 (JumpIf CNE ".Lca_rom_names_to_1E").
Proof.
  rom_names_prefix.
  exact (rom_names_local b 41 2 (JumpIf CNE) ".Lca_rom_names_to_1E" 8 51 eq_refl eq_refl).
Qed.
Lemma rom_names_op_43 b : RomNamesEncoding b 43 4 (Mov64 (Reg RAX) (RM (Mem (slot RSP 0)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_47 b : RomNamesEncoding b 47 2 (Jump ".Lca_rom_names_to_0R").
Proof.
  rom_names_prefix.
  exact (rom_names_local b 47 2 Jump ".Lca_rom_names_to_0R" 112 161 eq_refl eq_refl).
Qed.
Lemma rom_names_op_49 b : RomNamesEncoding b 49 2 (Jump ".Lca_rom_names_to_1X").
Proof.
  rom_names_prefix.
  exact (rom_names_local b 49 2 Jump ".Lca_rom_names_to_1X" 0 51 eq_refl eq_refl).
Qed.
Lemma rom_names_op_51 b : RomNamesEncoding b 51 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_55 b : RomNamesEncoding b 55 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_59 b : RomNamesEncoding b 59 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 59 6 (JumpIf CB) "ca_exhausted" (-673955) eq_refl).
Qed.
Lemma rom_names_op_65 b : RomNamesEncoding b 65 5 (Call "ca_f_rom_name").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 65 5 Call "ca_f_rom_name" (-1023) eq_refl).
Qed.
Lemma rom_names_op_70 b : RomNamesEncoding b 70 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RAX))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_75 b : RomNamesEncoding b 75 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_79 b : RomNamesEncoding b 79 5 (Mov64 (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_84 b : RomNamesEncoding b 84 5 (Mov64 (Reg RCX) (RM (Mem (slot RSP 16)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_89 b : RomNamesEncoding b 89 7 (Cmp (Reg RCX) (RM (Mem (slot R15 2584)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_96 b : RomNamesEncoding b 96 6 (JumpIf CAE "ca_error").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 96 6 (JumpIf CAE) "ca_error" (-673983) eq_refl).
Qed.
Lemma rom_names_op_102 b : RomNamesEncoding b 102 7 (Mov64 (Reg RDX) (RM (Mem (slot R15 1120)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_109 b : RomNamesEncoding b 109 4 (Mov64 (Mem (Addr RDX (Some (RCX,Sc8)) 0)) (RM (Reg RAX))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_113 b : RomNamesEncoding b 113 4 (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_117 b : RomNamesEncoding b 117 5 (Mov64 (Reg R8) (RM (Mem (slot RSP 8)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_122 b : RomNamesEncoding b 122 4 (Bin Sub (Reg R8) (Imm 1)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_126 b : RomNamesEncoding b 126 5 (Mov64 (Reg R9) (RM (Mem (slot RSP 16)))).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_131 b : RomNamesEncoding b 131 4 (Bin Add (Reg R9) (Imm 1)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_135 b : RomNamesEncoding b 135 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_139 b : RomNamesEncoding b 139 6 (JumpIf CB "ca_exhausted").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 139 6 (JumpIf CB) "ca_exhausted" (-674035) eq_refl).
Qed.
Lemma rom_names_op_145 b : RomNamesEncoding b 145 4 (Bin Add (Reg RSP) (Imm 40)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_149 b : RomNamesEncoding b 149 5 (Jump "ca_f_rom_names_to").
Proof.
  rom_names_prefix.
  exact (rom_names_transfer b 149 5 Jump "ca_f_rom_names_to" (-154) eq_refl).
Qed.
Lemma rom_names_op_154 b : RomNamesEncoding b 154 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_161 b : RomNamesEncoding b 161 4 (Bin Add (Reg RSP) (Imm 40)).
Proof. rom_names_literal. Qed.
Lemma rom_names_op_165 b : RomNamesEncoding b 165 1 Ret.
Proof. rom_names_literal. Qed.

End X64RomNamesBytes.
Print Assumptions X64RomNamesBytes.rom_names_step.
Print Assumptions X64RomNamesBytes.rom_names_op_11.
Print Assumptions X64RomNamesBytes.rom_names_op_41.
Print Assumptions X64RomNamesBytes.rom_names_op_47.
Print Assumptions X64RomNamesBytes.rom_names_op_49.
Print Assumptions X64RomNamesBytes.rom_names_op_59.
Print Assumptions X64RomNamesBytes.rom_names_op_65.
Print Assumptions X64RomNamesBytes.rom_names_op_96.
Print Assumptions X64RomNamesBytes.rom_names_op_109.
Print Assumptions X64RomNamesBytes.rom_names_op_139.
Print Assumptions X64RomNamesBytes.rom_names_op_149.
Print Assumptions X64RomNamesBytes.rom_names_op_165.
