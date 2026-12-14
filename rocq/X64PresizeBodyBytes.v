(** The entire ca_f_presize_tables function, checker.s lines 168878–169072.
    The executable PT_LOAD maps file offset 0x244a39 to PIE VA 0x245a39.
    SHA256 of the 804 bytes in [0x245a39,0x245d5d) of the checker pinned
    by X64DeclineBytes is
    c4154e0dbcbcdce7c847f62b68f550972a787b3af3bc8ca6af9da8c4823ab229.
    The window starts at the current PC and may end immediately after RET. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes
  X64PresizeBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes
  X64PresizeBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PresizeBodyBytes.

Definition fullPresizeBytes : list Z := [
  72;131;236;40; 77;139;167;200;5;0;0; 73;193;236;6; 77;141;108;36;255; 76;137;232;
  72;209;232; 73;9;197; 76;137;232; 72;193;232;2; 73;9;197; 76;137;232; 72;193;232;4;
  73;9;197; 76;137;232; 72;193;232;8; 73;9;197; 76;137;232; 72;193;232;16; 73;9;197;
  76;137;232; 72;193;232;32; 73;9;197; 73;141;93;1;
  73;137;220; 76;137;224; 72;131;224;7; 72;131;248;0; 15;133;147;0;0;0; 73;131;252;8;
  15;130;137;0;0;0; 72;184;0;0;0;0;0;0;0;16; 76;57;224; 114;122;
  76;137;224; 72;209;224; 72;131;192;2; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;140;207;24;6;0;0; 72;57;200; 119;88; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;68;207;96; 72;139;0; 72;131;248;0; 117;63;
  72;199;192;0;0;0;0; 72;137;68;36;32; 76;137;224; 72;131;232;8; 72;137;194;
  72;139;68;36;32; 72;199;193;0;0;0;0; 72;131;225;1; 73;59;132;207;24;6;0;0;
  15;131;179;141;246;255; 73;139;76;207;96; 72;137;20;193; 235;0;
  72;199;198;0;0;0;0;
  77;139;167;200;5;0;0; 73;193;236;9; 77;141;108;36;255; 76;137;232; 72;209;232;
  73;9;197; 76;137;232; 72;193;232;2; 73;9;197; 76;137;232; 72;193;232;4; 73;9;197;
  76;137;232; 72;193;232;8; 73;9;197; 76;137;232; 72;193;232;16; 73;9;197; 76;137;232;
  72;193;232;32; 73;9;197; 73;141;93;1;
  73;137;220; 76;137;224; 72;131;224;7; 72;131;248;0; 15;133;157;0;0;0; 73;131;252;8;
  15;130;147;0;0;0; 72;184;0;0;0;0;0;0;0;16; 76;57;224; 15;130;128;0;0;0;
  76;137;224; 72;209;224; 72;131;192;2; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;140;207;128;7;0;0; 72;57;200; 119;94; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;132;207;200;1;0;0; 72;139;0; 72;131;248;0; 117;66;
  72;199;192;0;0;0;0; 72;137;68;36;32; 76;137;224; 72;131;232;8; 72;137;194;
  72;139;68;36;32; 72;199;193;0;0;0;0; 72;131;225;1; 73;59;132;207;128;7;0;0;
  15;131;175;140;246;255; 73;139;140;207;200;1;0;0; 72;137;20;193; 235;0;
  72;199;198;0;0;0;0;
  77;139;167;200;5;0;0; 73;193;236;10; 77;141;108;36;255; 76;137;232; 72;209;232;
  73;9;197; 76;137;232; 72;193;232;2; 73;9;197; 76;137;232; 72;193;232;4; 73;9;197;
  76;137;232; 72;193;232;8; 73;9;197; 76;137;232; 72;193;232;16; 73;9;197; 76;137;232;
  72;193;232;32; 73;9;197; 73;141;93;1;
  73;137;220; 76;137;224; 72;131;224;7; 72;131;248;0; 15;133;157;0;0;0; 73;131;252;8;
  15;130;147;0;0;0; 72;184;0;0;0;0;0;0;0;16; 76;57;224; 15;130;128;0;0;0;
  76;137;224; 72;209;224; 72;131;192;2; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;140;207;160;7;0;0; 72;57;200; 119;94; 72;199;193;0;0;0;0; 72;131;225;1;
  73;139;132;207;232;1;0;0; 72;139;0; 72;131;248;0; 117;66;
  72;199;192;0;0;0;0; 72;137;68;36;32; 76;137;224; 72;131;232;8; 72;137;194;
  72;139;68;36;32; 72;199;193;0;0;0;0; 72;131;225;1; 73;59;132;207;160;7;0;0;
  15;131;168;139;246;255; 73;139;140;207;232;1;0;0; 72;137;20;193; 235;0;
  72;199;198;0;0;0;0; 72;199;192;0;0;0;0; 235;7; 72;199;192;0;0;0;0;
  72;131;196;40; 195].
Definition TotalImage b m := BytesAt m (presizePC b) (map B fullPresizeBytes).
Definition TotalFits b := 0 <= b /\ b + 2383197 < wordModulus.
Lemma total_size : List.length fullPresizeBytes = 804%nat.
Proof. reflexivity. Qed.
Lemma total_unsigned b i : TotalFits b -> (i <= 804)%nat ->
  U (presizeOffset b i) = b + 2382393 + Z.of_nat i.
Proof.
  intros [Low High] Bound. rewrite presize_address, U_W. apply Z.mod_small; lia.
Qed.
Lemma total_prefix_image b m : TotalImage b m -> PresizeImage b m.
Proof.
  intro Image. pose proof (subpiece_loaded _ _ _ 0 83 Image) as Prefix.
  rewrite offset_zero in Prefix. exact Prefix.
Qed.

(** The E and X labels in each group coincide. Conditional transfers name
    the E label and unconditional transfers name the X label. *)
Definition totalLabels b name :=
  if String.eqb name ".Lca_presize_tables_21221E" then presizeOffset b 250
  else if String.eqb name ".Lca_presize_tables_21221X" then presizeOffset b 250
  else if String.eqb name ".Lca_presize_tables_2221221E" then presizeOffset b 513
  else if String.eqb name ".Lca_presize_tables_2221221X" then presizeOffset b 513
  else if String.eqb name ".Lca_presize_tables_222221221E" then presizeOffset b 776
  else if String.eqb name ".Lca_presize_tables_222221221X" then presizeOffset b 776
  else if String.eqb name ".Lca_presize_tables_0Z" then presizeOffset b 792
  else if String.eqb name ".Lca_presize_tables_0R" then presizeOffset b 799
  else presizeLabels b name.

Definition totalTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (totalLabels b name)
  then Some (op name,width) else None.

Definition totalChoice (jump : bool) (target : Z) : option string :=
  match target with
  | 250 => Some (if jump then ".Lca_presize_tables_21221X" else ".Lca_presize_tables_21221E")
  | 513 => Some (if jump then ".Lca_presize_tables_2221221X" else ".Lca_presize_tables_2221221E")
  | 776 => Some (if jump then ".Lca_presize_tables_222221221X" else ".Lca_presize_tables_222221221E")
  | 799 => Some ".Lca_presize_tables_0R"
  | _ => None
  end.

(** Choose the candidate by its function-relative offset. Every transfer
    still checks the absolute x64 destination using RIP after the instruction
    plus the sign-extended displacement, including the jumps to ca_error. *)
Definition totalLocal b p width op jump delta :=
  let target := (U p - U (presizePC b) + Z.of_nat width + delta) mod wordModulus in
  match totalChoice jump target with
  | Some name => totalTransfer b p width op name delta
  | None => None
  end.

(** The prefix decoder also handles the later rounds of the same bit
    computation. The remaining opcodes include MOVABS with an eight-byte
    immediate and C7 with a sign-extended four-byte immediate. SIB 0xcf
    under REX.W+B selects R15 + RCX*8, SIB 0xc1 under REX.W selects
    RCX + RAX*8. *)
Definition totalTable disp := Addr R15 (Some (RCX,Sc8)) disp.
Definition decodeTotalTail b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 73 :: 137 :: 220 :: _ => Some (Mov64 (Reg R12) (RM (Reg RBX)),3%nat)
  | 76 :: 137 :: 224 :: _ => Some (Mov64 (Reg RAX) (RM (Reg R12)),3%nat)
  | 72 :: 131 :: 224 :: imm :: _ =>
      Some (Bin And (Reg RAX) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 131 :: 248 :: imm :: _ =>
      Some (Cmp (Reg RAX) (Imm (signExtend8 imm)),4%nat)
  | 15 :: 133 :: a :: c :: d :: e :: _ =>
      totalLocal b p 6 (JumpIf CNE) false (modeDisp32 a c d e)
  | 73 :: 131 :: 252 :: imm :: _ =>
      Some (Cmp (Reg R12) (Imm (signExtend8 imm)),4%nat)
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      totalLocal b p 6 (JumpIf CB) false (modeDisp32 a c d e)
  | 72 :: 184 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg RAX) (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])),10%nat)
  | 76 :: 57 :: 224 :: _ => Some (Cmp (Reg RAX) (RM (Reg R12)),3%nat)
  | 114 :: disp :: _ => totalLocal b p 2 (JumpIf CB) false (signExtend8 disp)
  | 72 :: 209 :: 224 :: _ => Some (Shift Shl (Reg RAX) (CImm 1),3%nat)
  | 72 :: 131 :: 192 :: imm :: _ =>
      Some (Bin Add (Reg RAX) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 199 :: 193 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 131 :: 225 :: imm :: _ =>
      Some (Bin And (Reg RCX) (Imm (signExtend8 imm)),4%nat)
  | 73 :: 139 :: 140 :: 207 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (totalTable (modeDisp32 a c d e)))),8%nat)
  | 72 :: 57 :: 200 :: _ => Some (Cmp (Reg RAX) (RM (Reg RCX)),3%nat)
  | 119 :: disp :: _ => totalLocal b p 2 (JumpIf CA) false (signExtend8 disp)
  | 73 :: 139 :: 68 :: 207 :: disp :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (totalTable (signExtend8 disp)))),5%nat)
  | 73 :: 139 :: 132 :: 207 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (totalTable (modeDisp32 a c d e)))),8%nat)
  | 72 :: 139 :: 0 :: _ => Some (Mov64 (Reg RAX) (RM (Mem (slot RAX 0))),3%nat)
  | 117 :: disp :: _ => totalLocal b p 2 (JumpIf CNE) false (signExtend8 disp)
  | 72 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 137 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg RAX)),5%nat)
  | 72 :: 131 :: 232 :: imm :: _ =>
      Some (Bin Sub (Reg RAX) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 137 :: 194 :: _ => Some (Mov64 (Reg RDX) (RM (Reg RAX)),3%nat)
  | 72 :: 139 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 73 :: 59 :: 132 :: 207 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (totalTable (modeDisp32 a c d e)))),8%nat)
  | 15 :: 131 :: a :: c :: d :: e :: _ =>
      totalTransfer b p 6 (JumpIf CAE) "ca_error" (modeDisp32 a c d e)
  | 73 :: 139 :: 76 :: 207 :: disp :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (totalTable (signExtend8 disp)))),5%nat)
  | 72 :: 137 :: 20 :: 193 :: _ =>
      Some (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (RM (Reg RDX)),4%nat)
  | 235 :: disp :: _ => totalLocal b p 2 Jump true (signExtend8 disp)
  | 72 :: 199 :: 198 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RSI) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 131 :: 196 :: imm :: _ =>
      Some (Bin Add (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 195 :: _ => Some (Ret,1%nat)
  | _ => None
  end.
Definition decodeTotal b p xs :=
  match decodePresize xs with
  | Some decoded => Some decoded
  | None => decodeTotalTail b p xs
  end.

Definition totalFetch b m p :=
  match decodeTotal b p (currentBytes m p 10) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition totalExecutable b m := Executable (totalLabels b) (totalFetch b m).
Fixpoint totalRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (totalRun b k Q)
      (execute (totalExecutable b (dmem (machine s))) s)
  end.

Definition totalPiece i width := firstn width (skipn i (map B fullPresizeBytes)).
Definition TotalEncoding b i width op :=
  List.length (totalPiece i width) = width /\ (width <= 10)%nat /\
  forall rest, decodeTotal b (presizeOffset b i) (totalPiece i width ++ rest) =
    Some (op,width).

Lemma total_fetch b m i width op : TotalEncoding b i width op -> TotalImage b m ->
  totalFetch b m (presizeOffset b i) = Some (op,presizeOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (presizeOffset b i) (totalPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold totalFetch. rewrite Window, Decode. unfold presizeOffset. now rewrite offset_add.
Qed.

Lemma total_step b n Q d i width op : TotalEncoding b i width op -> TotalImage b (dmem d) ->
  All (totalRun b n Q)
    (interp (totalLabels b) (presizeOffset b (i+width)) op d
      (fun t => Done (State t (presizeOffset b (i+width)))) (fun a t => Done (State t a))) ->
  totalRun b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros Decode Image Next. cbn [totalRun]. unfold execute, totalExecutable.
  cbn [fetch machine pc]. rewrite (total_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma total_relative b i n delta :
  W (U (presizeOffset b i) + n + delta) =
    W (b + (2382393 + Z.of_nat i + n + delta)).
Proof.
  rewrite presize_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2382393 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma total_transfer b i width op name delta :
  W (b + (2382393 + Z.of_nat i + Z.of_nat width + delta)) = totalLabels b name ->
  totalTransfer b (presizeOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold totalTransfer. now rewrite total_relative, At, eqb_refl. Qed.

Lemma total_target b i n delta :
  (U (presizeOffset b i) - U (presizePC b) + n + delta) mod wordModulus =
    (Z.of_nat i + n + delta) mod wordModulus.
Proof.
  unfold presizeOffset, offset. rewrite U_W.
  replace ((U (presizePC b) + Z.of_nat i) mod wordModulus - U (presizePC b) + n + delta)
    with ((U (presizePC b) + Z.of_nat i) mod wordModulus + (n + delta - U (presizePC b)))
    by lia.
  rewrite Z.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.
Lemma total_local b i width op jump delta name k :
  totalChoice jump (Z.of_nat k mod wordModulus) = Some name ->
  totalLabels b name = presizeOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  totalLocal b (presizeOffset b i) width op jump delta = Some (op name,width).
Proof.
  intros Choice Label Target. unfold totalLocal. rewrite total_target, Target, Choice.
  apply total_transfer. rewrite Label, presize_address. f_equal. lia.
Qed.
End X64PresizeBodyBytes.
Print Assumptions X64PresizeBodyBytes.total_prefix_image.
Print Assumptions X64PresizeBodyBytes.total_step.
Print Assumptions X64PresizeBodyBytes.total_transfer.
Print Assumptions X64PresizeBodyBytes.total_local.
