(** Complete ca_f_nanon_find, checker.s lines 139656–139737.
    PIE VA [0x225309,0x225468), file offset 0x224309 in the ELF pinned
    by X64DeclineBytes. SHA256 of the 351 bytes:
    354e1d562f40de16d5293581d22e640cd6ea578900995836ba27d97ecf695c72. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternNanonBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternNanonBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NanonFindBytes.

Definition nanonFindBytes : list Z := [
  72;131;236;88; 72;137;254; 72;131;230;1; 72;137;60;36; 73;199;196;0;0;0;0;
  77;139;148;247;40;2;0;0; 77;139;18; 73;131;194;8; 77;139;156;247;40;2;0;0;
  77;139;91;8; 73;141;67;2; 72;137;68;36;64; 77;139;143;48;170;0;0;
  76;15;175;12;36; 72;184;21;124;74;127;185;121;55;158; 73;15;175;192;
  73;189;21;124;74;127;185;121;55;158; 77;15;175;232; 73;193;237;32; 76;49;232;
  77;137;213; 73;247;229; 73;137;213; 72;199;199;0;0;0;0; 77;57;212;
  15;131;183;0;0;0; 77;137;235; 73;209;227; 76;3;92;36;64;
  77;59;156;247;224;7;0;0; 15;131;55;149;248;255; 73;139;156;247;40;2;0;0;
  74;139;28;219; 76;57;203; 119;27; 72;199;199;0;0;0;0; 77;137;232; 77;137;225;
  72;199;192;0;0;0;0; 233;149;0;0;0; 235;0; 76;41;203; 73;141;67;1;
  73;59;132;247;224;7;0;0; 15;131;246;148;248;255; 73;139;140;247;40;2;0;0;
  72;139;4;193; 72;57;248; 117;21; 72;141;123;255; 77;137;232; 77;137;225;
  72;199;192;1;0;0;0; 235;90; 235;0; 73;141;69;1; 73;141;77;1; 76;57;209;
  72;199;193;0;0;0;0; 72;199;194;1;0;0;0; 72;15;66;202; 72;15;175;193;
  73;137;197; 73;131;196;1; 73;131;238;1; 15;130;149;148;248;255;
  233;64;255;255;255; 233;148;148;248;255; 72;199;192;0;0;0;0;
  72;199;199;0;0;0;0; 73;199;192;0;0;0;0; 73;199;193;0;0;0;0; 72;131;196;88;
  195].
Definition NanonFindImage b m := BytesAt m (nanonFindPC b) (map B nanonFindBytes).
Definition nanonFindOffset b i := offset (nanonFindPC b) i.
Definition NanonFindFits b := InternNanonFits b.

Lemma nanon_find_start b : nanonFindOffset b 0 = nanonFindPC b.
Proof. apply offset_zero. Qed.
Lemma nanon_find_address b i : nanonFindOffset b i = W (b + 2249481 + Z.of_nat i).
Proof. unfold nanonFindOffset, nanonFindPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma nanon_find_addresses b : NanonFindFits b ->
  forall i, (i <= 351)%nat -> U (nanonFindOffset b i) = b + 2249481 + Z.of_nat i.
Proof.
  intros [Low High] i Bound. rewrite nanon_find_address, U_W. apply Z.mod_small; lia.
Qed.
Lemma nanon_find_end b : nanonFindOffset b 351 = nanonPushPC b.
Proof. rewrite nanon_find_address. unfold nanonPushPC. f_equal. lia. Qed.

Definition nanonFindLabels b name :=
  if String.eqb name ".Lca_nanon_find_221H" then nanonFindOffset b 121
  else if String.eqb name ".Lca_nanon_find_221X" then nanonFindOffset b 313
  else if String.eqb name ".Lca_nanon_find_22161221E" then nanonFindOffset b 199
  else if String.eqb name ".Lca_nanon_find_22161221X" then nanonFindOffset b 199
  else if String.eqb name ".Lca_nanon_find_221621E" then nanonFindOffset b 258
  else if String.eqb name ".Lca_nanon_find_221621X" then nanonFindOffset b 258
  else if String.eqb name ".Lca_nanon_find_0R" then nanonFindOffset b 346
  else if String.eqb name "ca_error" then pinErrorPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b
  else W 0.
Definition nanonFindTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (nanonFindLabels b name)
  then Some (op name,width) else None.

(** The two EB 00 encodings name different fallthrough labels. In each
    case the chosen target is checked against the signed displacement. *)
Definition nanonFindShortLabel i :=
  if Z.eqb i 197 then ".Lca_nanon_find_22161221X"
  else if Z.eqb i 256 then ".Lca_nanon_find_221621X"
  else ".Lca_nanon_find_0R".
Definition nanonFindShort b p delta :=
  nanonFindTransfer b p 2 Jump (nanonFindShortLabel (U (sub p (nanonFindPC b)))) delta.

Definition decodeNanonFind b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 15 :: 131 :: a :: c :: d :: e :: _ =>
      let delta := modeDisp32 a c d e in
      nanonFindTransfer b p 6 (JumpIf CAE)
        (if Z.eqb delta 183 then ".Lca_nanon_find_221X" else "ca_error") delta
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      nanonFindTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 119 :: disp :: _ =>
      nanonFindTransfer b p 2 (JumpIf CA) ".Lca_nanon_find_22161221E" (signExtend8 disp)
  | 117 :: disp :: _ =>
      nanonFindTransfer b p 2 (JumpIf CNE) ".Lca_nanon_find_221621E" (signExtend8 disp)
  | 233 :: a :: c :: d :: e :: _ =>
      let delta := modeDisp32 a c d e in
      nanonFindTransfer b p 5 Jump
        (if Z.eqb delta 149 then ".Lca_nanon_find_0R"
         else if Z.eqb delta (-192) then ".Lca_nanon_find_221H" else "ca_error") delta
  | 235 :: disp :: _ => nanonFindShort b p (signExtend8 disp)
  | 72 :: 131 :: 236 :: a :: _ =>
      Some (Bin Sub (Reg RSP) (Imm (signExtend8 a)),4%nat)
  | 72 :: 137 :: 254 :: _ =>
      Some (Mov64 (Reg RSI) (RM (Reg RDI)),3%nat)
  | 72 :: 131 :: 230 :: a :: _ =>
      Some (Bin And (Reg RSI) (Imm (signExtend8 a)),4%nat)
  | 72 :: 137 :: 60 :: 36 :: _ =>
      Some (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI)),4%nat)
  | 73 :: 199 :: 196 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R12) (Imm (modeDisp32 a c d e)),7%nat)
  | 77 :: 139 :: 148 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R10) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 77 :: 139 :: 18 :: _ =>
      Some (Mov64 (Reg R10) (RM (Mem (slot R10 0))),3%nat)
  | 73 :: 131 :: 194 :: a :: _ =>
      Some (Bin Add (Reg R10) (Imm (signExtend8 a)),4%nat)
  | 77 :: 139 :: 156 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 77 :: 139 :: 91 :: a :: _ =>
      Some (Mov64 (Reg R11) (RM (Mem (slot R11 (signExtend8 a)))),4%nat)
  | 73 :: 141 :: 67 :: a :: _ =>
      Some (Lea RAX (slot R11 (signExtend8 a)),4%nat)
  | 72 :: 137 :: 68 :: 36 :: a :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 a))) (RM (Reg RAX)),5%nat)
  | 77 :: 139 :: 143 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R9) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 76 :: 15 :: 175 :: 12 :: 36 :: _ =>
      Some (IMul R9 (RM (Mem (slot RSP 0))),5%nat)
  | 72 :: 184 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg RAX) (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])),10%nat)
  | 73 :: 15 :: 175 :: 192 :: _ =>
      Some (IMul RAX (RM (Reg R8)),4%nat)
  | 73 :: 189 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg R13) (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])),10%nat)
  | 77 :: 15 :: 175 :: 232 :: _ =>
      Some (IMul R13 (RM (Reg R8)),4%nat)
  | 73 :: 193 :: 237 :: a :: _ =>
      Some (Shift Shr (Reg R13) (CImm a),4%nat)
  | 76 :: 49 :: 232 :: _ =>
      Some (Bin Xor (Reg RAX) (RM (Reg R13)),3%nat)
  | 77 :: 137 :: 213 :: _ =>
      Some (Mov64 (Reg R13) (RM (Reg R10)),3%nat)
  | 73 :: 247 :: 229 :: _ =>
      Some (Mul (Reg R13),3%nat)
  | 73 :: 137 :: 213 :: _ =>
      Some (Mov64 (Reg R13) (RM (Reg RDX)),3%nat)
  | 72 :: 199 :: 199 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RDI) (Imm (modeDisp32 a c d e)),7%nat)
  | 77 :: 57 :: 212 :: _ =>
      Some (Cmp (Reg R12) (RM (Reg R10)),3%nat)
  | 77 :: 137 :: 235 :: _ =>
      Some (Mov64 (Reg R11) (RM (Reg R13)),3%nat)
  | 73 :: 209 :: 227 :: _ =>
      Some (Shift Shl (Reg R11) (CImm 1),3%nat)
  | 76 :: 3 :: 92 :: 36 :: a :: _ =>
      Some (Bin Add (Reg R11) (RM (Mem (slot RSP (signExtend8 a)))),5%nat)
  | 77 :: 59 :: 156 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 73 :: 139 :: 156 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RBX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 74 :: 139 :: 28 :: 219 :: _ =>
      Some (Mov64 (Reg RBX) (RM (Mem (Addr RBX (Some (R11,Sc8)) 0))),4%nat)
  | 76 :: 57 :: 203 :: _ =>
      Some (Cmp (Reg RBX) (RM (Reg R9)),3%nat)
  | 77 :: 137 :: 232 :: _ =>
      Some (Mov64 (Reg R8) (RM (Reg R13)),3%nat)
  | 77 :: 137 :: 225 :: _ =>
      Some (Mov64 (Reg R9) (RM (Reg R12)),3%nat)
  | 72 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (Imm (modeDisp32 a c d e)),7%nat)
  | 76 :: 41 :: 203 :: _ =>
      Some (Bin Sub (Reg RBX) (RM (Reg R9)),3%nat)
  | 73 :: 59 :: 132 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 73 :: 139 :: 140 :: 247 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 72 :: 139 :: 4 :: 193 :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (Addr RCX (Some (RAX,Sc8)) 0))),4%nat)
  | 72 :: 57 :: 248 :: _ =>
      Some (Cmp (Reg RAX) (RM (Reg RDI)),3%nat)
  | 72 :: 141 :: 123 :: a :: _ =>
      Some (Lea RDI (slot RBX (signExtend8 a)),4%nat)
  | 73 :: 141 :: 69 :: a :: _ =>
      Some (Lea RAX (slot R13 (signExtend8 a)),4%nat)
  | 73 :: 141 :: 77 :: a :: _ =>
      Some (Lea RCX (slot R13 (signExtend8 a)),4%nat)
  | 76 :: 57 :: 209 :: _ =>
      Some (Cmp (Reg RCX) (RM (Reg R10)),3%nat)
  | 72 :: 199 :: 193 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 199 :: 194 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RDX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 15 :: 66 :: 202 :: _ =>
      Some (Cmov CB RCX (Reg RDX),4%nat)
  | 72 :: 15 :: 175 :: 193 :: _ =>
      Some (IMul RAX (RM (Reg RCX)),4%nat)
  | 73 :: 137 :: 197 :: _ =>
      Some (Mov64 (Reg R13) (RM (Reg RAX)),3%nat)
  | 73 :: 131 :: 196 :: a :: _ =>
      Some (Bin Add (Reg R12) (Imm (signExtend8 a)),4%nat)
  | 73 :: 131 :: 238 :: a :: _ =>
      Some (Bin Sub (Reg R14) (Imm (signExtend8 a)),4%nat)
  | 73 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R8) (Imm (modeDisp32 a c d e)),7%nat)
  | 73 :: 199 :: 193 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R9) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 131 :: 196 :: a :: _ =>
      Some (Bin Add (Reg RSP) (Imm (signExtend8 a)),4%nat)
  | 195 :: _ =>
      Some (Ret,1%nat)
  | _ => None
  end.

Definition nanonFindFetch b m p :=
  match decodeNanonFind b p (currentBytes m p 10) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition nanonFindExecutable b m := Executable (nanonFindLabels b) (nanonFindFetch b m).
Fixpoint nanonFindRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (nanonFindRun b k Q)
      (execute (nanonFindExecutable b (dmem (machine s))) s)
  end.

Definition nanonFindPiece i width := firstn width (skipn i (map B nanonFindBytes)).
Definition NanonFindEncoding b i width op :=
  List.length (nanonFindPiece i width) = width /\ (width <= 10)%nat /\
  forall rest, decodeNanonFind b (nanonFindOffset b i) (nanonFindPiece i width ++ rest) =
    Some (op,width).
Lemma nanon_find_fetch b m i width op :
  NanonFindEncoding b i width op -> NanonFindImage b m ->
  nanonFindFetch b m (nanonFindOffset b i) = Some (op,nanonFindOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (nanonFindOffset b i) (nanonFindPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold nanonFindFetch. rewrite Window, Decode. unfold nanonFindOffset. now rewrite offset_add.
Qed.
Lemma nanon_find_step b n Q d i width op :
  NanonFindEncoding b i width op -> NanonFindImage b (dmem d) ->
  All (nanonFindRun b n Q)
    (interp (nanonFindLabels b) (nanonFindOffset b (i+width)) op d
      (fun t => Done (State t (nanonFindOffset b (i+width)))) (fun a t => Done (State t a))) ->
  nanonFindRun b (Datatypes.S n) Q (State d (nanonFindOffset b i)).
Proof.
  intros Decode Image Next. cbn [nanonFindRun]. unfold execute, nanonFindExecutable.
  cbn [fetch machine pc]. rewrite (nanon_find_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma nanon_find_relative b i n delta :
  W (U (nanonFindOffset b i) + n + delta) =
    W (b + (2249481 + Z.of_nat i + n + delta)).
Proof.
  rewrite nanon_find_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2249481 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma nanon_find_transfer b i width op name delta :
  W (b + (2249481 + Z.of_nat i + Z.of_nat width + delta)) = nanonFindLabels b name ->
  nanonFindTransfer b (nanonFindOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold nanonFindTransfer. now rewrite nanon_find_relative, At, eqb_refl. Qed.
Lemma nanon_find_local b i width op name delta k :
  nanonFindLabels b name = nanonFindOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  nanonFindTransfer b (nanonFindOffset b i) width op name delta = Some (op name,width).
Proof. intros Label Target. apply nanon_find_transfer. rewrite Label, nanon_find_address. f_equal. lia. Qed.

Lemma nanon_find_delta b i : (i < 351)%nat ->
  U (sub (nanonFindOffset b i) (nanonFindPC b)) = Z.of_nat i.
Proof.
  intro Small. unfold nanonFindOffset, offset. rewrite sub_unsigned, U_W.
  rewrite Zminus_mod_idemp_l by (unfold wordModulus; lia).
  replace (U (nanonFindPC b) + Z.of_nat i - U (nanonFindPC b)) with (Z.of_nat i) by lia.
  apply Z.mod_small. unfold wordModulus. lia.
Qed.
Lemma nanon_find_short b i delta k :
  (i < 351)%nat ->
  nanonFindLabels b (nanonFindShortLabel (Z.of_nat i)) = nanonFindOffset b k ->
  Z.of_nat i + 2 + delta = Z.of_nat k ->
  nanonFindShort b (nanonFindOffset b i) delta =
    Some (Jump (nanonFindShortLabel (Z.of_nat i)),2%nat).
Proof.
  intros Small Label Target. unfold nanonFindShort. rewrite nanon_find_delta by exact Small.
  exact (nanon_find_local b i 2 Jump (nanonFindShortLabel (Z.of_nat i)) delta k Label Target).
Qed.

Local Ltac nanon_find_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac nanon_find_literal := nanon_find_prefix; reflexivity.
Lemma nanon_find_op_0 b : NanonFindEncoding b 0 4 (Bin Sub (Reg RSP) (Imm 88)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_4 b : NanonFindEncoding b 4 3 (Mov64 (Reg RSI) (RM (Reg RDI))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_7 b : NanonFindEncoding b 7 4 (Bin And (Reg RSI) (Imm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_11 b : NanonFindEncoding b 11 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_15 b : NanonFindEncoding b 15 7 (Mov64 (Reg R12) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_22 b : NanonFindEncoding b 22 8
  (Mov64 (Reg R10) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_30 b : NanonFindEncoding b 30 3 (Mov64 (Reg R10) (RM (Mem (slot R10 0)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_33 b : NanonFindEncoding b 33 4 (Bin Add (Reg R10) (Imm 8)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_37 b : NanonFindEncoding b 37 8
  (Mov64 (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_45 b : NanonFindEncoding b 45 4 (Mov64 (Reg R11) (RM (Mem (slot R11 8)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_49 b : NanonFindEncoding b 49 4 (Lea RAX (slot R11 2)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_53 b : NanonFindEncoding b 53 5 (Mov64 (Mem (slot RSP 64)) (RM (Reg RAX))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_58 b : NanonFindEncoding b 58 7 (Mov64 (Reg R9) (RM (Mem (slot R15 43568)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_65 b : NanonFindEncoding b 65 5 (IMul R9 (RM (Mem (slot RSP 0)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_70 b : NanonFindEncoding b 70 10 (Mov64 (Reg RAX) (Imm 11400714819323198485)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_80 b : NanonFindEncoding b 80 4 (IMul RAX (RM (Reg R8))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_84 b : NanonFindEncoding b 84 10 (Mov64 (Reg R13) (Imm 11400714819323198485)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_94 b : NanonFindEncoding b 94 4 (IMul R13 (RM (Reg R8))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_98 b : NanonFindEncoding b 98 4 (Shift Shr (Reg R13) (CImm 32)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_102 b : NanonFindEncoding b 102 3 (Bin Xor (Reg RAX) (RM (Reg R13))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_105 b : NanonFindEncoding b 105 3 (Mov64 (Reg R13) (RM (Reg R10))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_108 b : NanonFindEncoding b 108 3 (Mul (Reg R13)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_111 b : NanonFindEncoding b 111 3 (Mov64 (Reg R13) (RM (Reg RDX))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_114 b : NanonFindEncoding b 114 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_121 b : NanonFindEncoding b 121 3 (Cmp (Reg R12) (RM (Reg R10))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_124 b : NanonFindEncoding b 124 6 (JumpIf CAE ".Lca_nanon_find_221X").
Proof.
  nanon_find_prefix.
  exact (nanon_find_local b 124 6 (JumpIf CAE) ".Lca_nanon_find_221X" 183 313 eq_refl eq_refl).
Qed.
Lemma nanon_find_op_130 b : NanonFindEncoding b 130 3 (Mov64 (Reg R11) (RM (Reg R13))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_133 b : NanonFindEncoding b 133 3 (Shift Shl (Reg R11) (CImm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_136 b : NanonFindEncoding b 136 5 (Bin Add (Reg R11) (RM (Mem (slot RSP 64)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_141 b : NanonFindEncoding b 141 8
  (Cmp (Reg R11) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2016)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_149 b : NanonFindEncoding b 149 6 (JumpIf CAE "ca_error").
Proof.
  nanon_find_prefix.
  exact (nanon_find_transfer b 149 6 (JumpIf CAE) "ca_error" (-486089) eq_refl).
Qed.
Lemma nanon_find_op_155 b : NanonFindEncoding b 155 8
  (Mov64 (Reg RBX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_163 b : NanonFindEncoding b 163 4
  (Mov64 (Reg RBX) (RM (Mem (Addr RBX (Some (R11,Sc8)) 0)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_167 b : NanonFindEncoding b 167 3 (Cmp (Reg RBX) (RM (Reg R9))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_170 b : NanonFindEncoding b 170 2 (JumpIf CA ".Lca_nanon_find_22161221E").
Proof.
  nanon_find_prefix.
  exact (nanon_find_local b 170 2 (JumpIf CA) ".Lca_nanon_find_22161221E" 27 199 eq_refl eq_refl).
Qed.
Lemma nanon_find_op_172 b : NanonFindEncoding b 172 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_179 b : NanonFindEncoding b 179 3 (Mov64 (Reg R8) (RM (Reg R13))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_182 b : NanonFindEncoding b 182 3 (Mov64 (Reg R9) (RM (Reg R12))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_185 b : NanonFindEncoding b 185 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_192 b : NanonFindEncoding b 192 5 (Jump ".Lca_nanon_find_0R").
Proof.
  nanon_find_prefix.
  exact (nanon_find_local b 192 5 Jump ".Lca_nanon_find_0R" 149 346 eq_refl eq_refl).
Qed.
Lemma nanon_find_op_197 b : NanonFindEncoding b 197 2 (Jump ".Lca_nanon_find_22161221X").
Proof.
  nanon_find_prefix.
  exact (nanon_find_short b 197 0 199 ltac:(lia) eq_refl eq_refl).
Qed.
Lemma nanon_find_op_199 b : NanonFindEncoding b 199 3 (Bin Sub (Reg RBX) (RM (Reg R9))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_202 b : NanonFindEncoding b 202 4 (Lea RAX (slot R11 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_206 b : NanonFindEncoding b 206 8
  (Cmp (Reg RAX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 2016)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_214 b : NanonFindEncoding b 214 6 (JumpIf CAE "ca_error").
Proof.
  nanon_find_prefix.
  exact (nanon_find_transfer b 214 6 (JumpIf CAE) "ca_error" (-486154) eq_refl).
Qed.
Lemma nanon_find_op_220 b : NanonFindEncoding b 220 8
  (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RSI,Sc8)) 552)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_228 b : NanonFindEncoding b 228 4
  (Mov64 (Reg RAX) (RM (Mem (Addr RCX (Some (RAX,Sc8)) 0)))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_232 b : NanonFindEncoding b 232 3 (Cmp (Reg RAX) (RM (Reg RDI))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_235 b : NanonFindEncoding b 235 2 (JumpIf CNE ".Lca_nanon_find_221621E").
Proof.
  nanon_find_prefix.
  exact (nanon_find_local b 235 2 (JumpIf CNE) ".Lca_nanon_find_221621E" 21 258 eq_refl eq_refl).
Qed.
Lemma nanon_find_op_237 b : NanonFindEncoding b 237 4 (Lea RDI (slot RBX (-1))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_241 b : NanonFindEncoding b 241 3 (Mov64 (Reg R8) (RM (Reg R13))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_244 b : NanonFindEncoding b 244 3 (Mov64 (Reg R9) (RM (Reg R12))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_247 b : NanonFindEncoding b 247 7 (Mov64 (Reg RAX) (Imm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_254 b : NanonFindEncoding b 254 2 (Jump ".Lca_nanon_find_0R").
Proof.
  nanon_find_prefix.
  exact (nanon_find_short b 254 90 346 ltac:(lia) eq_refl eq_refl).
Qed.
Lemma nanon_find_op_256 b : NanonFindEncoding b 256 2 (Jump ".Lca_nanon_find_221621X").
Proof.
  nanon_find_prefix.
  exact (nanon_find_short b 256 0 258 ltac:(lia) eq_refl eq_refl).
Qed.
Lemma nanon_find_op_258 b : NanonFindEncoding b 258 4 (Lea RAX (slot R13 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_262 b : NanonFindEncoding b 262 4 (Lea RCX (slot R13 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_266 b : NanonFindEncoding b 266 3 (Cmp (Reg RCX) (RM (Reg R10))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_269 b : NanonFindEncoding b 269 7 (Mov64 (Reg RCX) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_276 b : NanonFindEncoding b 276 7 (Mov64 (Reg RDX) (Imm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_283 b : NanonFindEncoding b 283 4 (Cmov CB RCX (Reg RDX)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_287 b : NanonFindEncoding b 287 4 (IMul RAX (RM (Reg RCX))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_291 b : NanonFindEncoding b 291 3 (Mov64 (Reg R13) (RM (Reg RAX))).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_294 b : NanonFindEncoding b 294 4 (Bin Add (Reg R12) (Imm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_298 b : NanonFindEncoding b 298 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_302 b : NanonFindEncoding b 302 6 (JumpIf CB "ca_exhausted").
Proof.
  nanon_find_prefix.
  exact (nanon_find_transfer b 302 6 (JumpIf CB) "ca_exhausted" (-486251) eq_refl).
Qed.
Lemma nanon_find_op_308 b : NanonFindEncoding b 308 5 (Jump ".Lca_nanon_find_221H").
Proof.
  nanon_find_prefix.
  exact (nanon_find_local b 308 5 Jump ".Lca_nanon_find_221H" (-192) 121 eq_refl eq_refl).
Qed.
Lemma nanon_find_op_313 b : NanonFindEncoding b 313 5 (Jump "ca_error").
Proof.
  nanon_find_prefix.
  exact (nanon_find_transfer b 313 5 Jump "ca_error" (-486252) eq_refl).
Qed.
Lemma nanon_find_op_318 b : NanonFindEncoding b 318 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_325 b : NanonFindEncoding b 325 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_332 b : NanonFindEncoding b 332 7 (Mov64 (Reg R8) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_339 b : NanonFindEncoding b 339 7 (Mov64 (Reg R9) (Imm 0)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_346 b : NanonFindEncoding b 346 4 (Bin Add (Reg RSP) (Imm 88)).
Proof. nanon_find_literal. Qed.
Lemma nanon_find_op_350 b : NanonFindEncoding b 350 1 Ret.
Proof. nanon_find_literal. Qed.

End X64NanonFindBytes.
Print Assumptions X64NanonFindBytes.nanon_find_step.
Print Assumptions X64NanonFindBytes.nanon_find_op_22.
Print Assumptions X64NanonFindBytes.nanon_find_op_108.
Print Assumptions X64NanonFindBytes.nanon_find_op_149.
Print Assumptions X64NanonFindBytes.nanon_find_op_197.
Print Assumptions X64NanonFindBytes.nanon_find_op_256.
Print Assumptions X64NanonFindBytes.nanon_find_op_308.
Print Assumptions X64NanonFindBytes.nanon_find_op_350.
