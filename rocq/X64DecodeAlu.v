(** REX.W integer instructions in the checker. The opcode and prefix
    have already been consumed. Widths here count only bytes in [xs],
    including any ModR/M, SIB, displacement and immediate fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64DecodeRM.
Import ListNotations X64Words X64 X64DecodeRM.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DecodeAlu.

(** The two directions share the same register and addressing decoder.
    X64 instructions use destination first, including both CMP forms. *)
Definition aluRegisters rex xs (toReg : bool) (op : rm -> operand -> instruction)
    : option (instruction * nat) :=
  match decodeRM rex xs with
  | Some (r,other,n) =>
      let i := if toReg then op (Reg r) (RM other) else op other (RM (Reg r)) in
      Some (i,n)
  | None => None
  end.

Definition aluImmediate width used xs (op : operand -> instruction)
    : option (instruction * nat) :=
  match signedLE width (skipn used xs) with
  | Some z => Some (op (Imm z),(used + width)%nat)
  | None => None
  end.

(** In group opcodes, ModR/M.reg is an opcode extension. REX.R would
    yield R8 through R15 in decodeRM. Reject all such encodings here. *)
Definition aluGroupOp (field : reg) : option (rm -> operand -> instruction) :=
  match field with
  | RAX => Some (Bin Add)  (* /0 *)
  | RCX => Some (Bin Or)   (* /1 *)
  | RSP => Some (Bin And)  (* /4 *)
  | RBP => Some (Bin Sub)  (* /5 *)
  | RDI => Some Cmp        (* /7 *)
  | _ => None
  end.

Definition aluGroup rex width xs : option (instruction * nat) :=
  match decodeRM rex xs with
  | Some (field,dst,n) =>
      match aluGroupOp field with
      | Some op => aluImmediate width n xs (op dst)
      | None => None
      end
  | None => None
  end.

(** 69 and 6B multiply a register or memory source by an immediate
    into a register. The two-operand IMul syntax reads its destination,
    so accept exactly the case where this is the encoded source. *)
Definition aluIMul rex width xs : option (instruction * nat) :=
  match decodeRM rex xs with
  | Some (dst,Reg src,n) =>
      if reg_eq_dec src dst then aluImmediate width n xs (IMul dst) else None
  | _ => None
  end.

Definition aluShiftOp (field : reg) : option shift :=
  match field with
  | RSP => Some Shl  (* /4 *)
  | RBP => Some Shr  (* /5 *)
  | RDI => Some Sar  (* /7 *)
  | _ => None
  end.

Definition aluShift rex (amount : option count) xs : option (instruction * nat) :=
  match decodeRM rex xs with
  | Some (field,dst,n) =>
      match aluShiftOp field with
      | Some op =>
          match amount with
          | None => (* C1: unsigned byte, masked by X64.shiftCount *)
              match skipn n xs with
              | b :: _ => Some (Shift op dst (CImm (UB b)),Datatypes.S n)
              | [] => None
              end
          | Some c => Some (Shift op dst c,n)
          end
      | None => None
      end
  | None => None
  end.

Inductive aluForm :=
| RegisterForm (toReg : bool) (op : rm -> operand -> instruction)
| AccumulatorForm (op : operand -> instruction)
| IMulForm (width : nat)
| GroupForm (width : nat)
| ShiftForm (amount : option count)
| MulForm.

Definition aluOpcode (opcode : Z) : option aluForm :=
  match opcode with
  | 1 => Some (RegisterForm false (Bin Add))
  | 3 => Some (RegisterForm true (Bin Add))
  | 5 => Some (AccumulatorForm (Bin Add (Reg RAX)))
  | 9 => Some (RegisterForm false (Bin Or))
  | 11 => Some (RegisterForm true (Bin Or))
  | 33 => Some (RegisterForm false (Bin And))
  | 35 => Some (RegisterForm true (Bin And))
  | 37 => Some (AccumulatorForm (Bin And (Reg RAX)))
  | 41 => Some (RegisterForm false (Bin Sub))
  | 43 => Some (RegisterForm true (Bin Sub))
  | 49 => Some (RegisterForm false (Bin Xor))
  | 51 => Some (RegisterForm true (Bin Xor))
  | 57 => Some (RegisterForm false Cmp)
  | 59 => Some (RegisterForm true Cmp)
  | 61 => Some (AccumulatorForm (Cmp (Reg RAX)))
  | 105 => Some (IMulForm 4)
  | 107 => Some (IMulForm 1)
  | 129 => Some (GroupForm 4)
  | 131 => Some (GroupForm 1)
  | 193 => Some (ShiftForm None)
  | 209 => Some (ShiftForm (Some (CImm 1)))
  | 211 => Some (ShiftForm (Some CLow))
  | 247 => Some MulForm
  | _ => None
  end.

Definition decodeALU (rex opcode : Z) (xs : list byte) : option (instruction * nat) :=
  if (72 <=? rex) && (rex <=? 79) then
    match aluOpcode opcode with
    | Some (RegisterForm dir op) => aluRegisters rex xs dir op
    | Some (AccumulatorForm op) => aluImmediate 4 0 xs op
    | Some (IMulForm width) => aluIMul rex width xs
    | Some (GroupForm width) => aluGroup rex width xs
    | Some (ShiftForm amount) => aluShift rex amount xs
    | Some MulForm =>
        match decodeRM rex xs with
        | Some (RSP,src,n) => Some (Mul src,n)  (* F7 /4 *)
        | _ => None
        end
    | None => None
    end
  else None.

Lemma signedLE_after_prefix width used xs tail z :
  (used <= List.length xs)%nat ->
  signedLE width (skipn used xs) = Some z ->
  (used + width <= List.length xs)%nat /\
  signedLE width (skipn used (xs ++ tail)) = Some z.
Proof.
  intros Fit Read.
  destruct (signedLE_prefix width (skipn used xs) tail z Read) as [Bound Extend].
  rewrite skipn_length in Bound. split; [lia|].
  rewrite skipn_app. replace (used - List.length xs)%nat with 0%nat by lia.
  exact Extend.
Qed.

Lemma aluImmediate_prefix width used xs tail emit op n :
  (used <= List.length xs)%nat ->
  aluImmediate width used xs emit = Some (op,n) ->
  (n <= List.length xs)%nat /\ aluImmediate width used (xs ++ tail) emit = Some (op,n).
Proof.
  intro Fit. unfold aluImmediate.
  destruct (signedLE width (skipn used xs)) as [z|] eqn:Read; [|discriminate].
  destruct (signedLE_after_prefix width used xs tail z Fit Read) as [Bound Extend].
  rewrite Extend. intro Result. split; [inversion Result; lia|exact Result].
Qed.

Theorem decodeALU_prefix rex opcode xs tail op n :
  decodeALU rex opcode xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodeALU rex opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold decodeALU. destruct ((72 <=? rex) && (rex <=? 79)); [|discriminate].
  destruct (aluOpcode opcode) as [form|]; [|discriminate].
  destruct form as [dir emit|emit|width|width|amount|].
  - unfold aluRegisters.
    destruct (decodeRM rex xs) as [[[r other] used]|] eqn:Read; [|discriminate].
    destruct (decodeRM_prefix rex xs tail r other used Read) as [Bound Extend].
    rewrite Extend. intro Result. split; [inversion Result; lia|exact Result].
  - exact (aluImmediate_prefix 4 0 xs tail emit op n (Nat.le_0_l _)).
  - unfold aluIMul.
    destruct (decodeRM rex xs) as [[[dst src] used]|] eqn:Read; [|discriminate].
    destruct (decodeRM_prefix rex xs tail dst src used Read) as [Bound Extend].
    rewrite Extend. destruct src as [r|a]; [|discriminate].
    destruct (reg_eq_dec r dst); [|discriminate].
    exact (aluImmediate_prefix width used xs tail (IMul dst) op n Bound).
  - unfold aluGroup.
    destruct (decodeRM rex xs) as [[[field dst] used]|] eqn:Read; [|discriminate].
    destruct (decodeRM_prefix rex xs tail field dst used Read) as [Bound Extend].
    rewrite Extend. destruct (aluGroupOp field) as [emit|]; [|discriminate].
    exact (aluImmediate_prefix width used xs tail (emit dst) op n Bound).
  - unfold aluShift.
    destruct (decodeRM rex xs) as [[[field dst] used]|] eqn:Read; [|discriminate].
    destruct (decodeRM_prefix rex xs tail field dst used Read) as [Bound Extend].
    rewrite Extend. destruct (aluShiftOp field); [|discriminate].
    destruct amount.
    + intro Result. split; [inversion Result; lia|exact Result].
    + rewrite skipn_app. replace (used - List.length xs)%nat with 0%nat by lia.
      destruct (skipn used xs) as [|b rest] eqn:Byte; [discriminate|].
      apply (f_equal (@List.length byte)) in Byte. rewrite skipn_length in Byte.
      cbn [List.length] in Byte. intro Result. split; [inversion Result; lia|exact Result].
  - destruct (decodeRM rex xs) as [[[field src] used]|] eqn:Read; [|discriminate].
    destruct (decodeRM_prefix rex xs tail field src used Read) as [Bound Extend].
    rewrite Extend. destruct field; try discriminate.
    intro Result. split; [inversion Result; lia|exact Result].
Qed.

(** Examples from the pinned checker, with arbitrary bytes after each
    instruction. The immediate in the memory CMP at 0x206ddd follows
    a four-byte displacement. The OR at 0x256882 also has a SIB byte. *)
Lemma alu_register_examples tail :
  decodeALU 73 1 (B 221 :: tail) = Some (Bin Add (Reg R13) (RM (Reg RBX)),1%nat) /\
  decodeALU 72 3 (map B [68;36;48] ++ tail) =
    Some (Bin Add (Reg RAX) (RM (Mem (Addr RSP None 48))),3%nat) /\
  decodeALU 73 43 (B 71 :: B 8 :: tail) =
    Some (Bin Sub (Reg RAX) (RM (Mem (Addr R15 None 8))),2%nat) /\
  decodeALU 76 49 (B 232 :: tail) = Some (Bin Xor (Reg RAX) (RM (Reg R13)),1%nat) /\
  decodeALU 73 57 (B 193 :: tail) = Some (Cmp (Reg R9) (RM (Reg RAX)),1%nat) /\
  decodeALU 73 59 (map B [135;184;8;0;0] ++ tail) =
    Some (Cmp (Reg RAX) (RM (Mem (Addr R15 None 2232))),5%nat).
Proof. repeat split; reflexivity. Qed.

Lemma alu_immediate_examples tail :
  decodeALU 72 5 (map B [0;0;1;0] ++ tail) =
    Some (Bin Add (Reg RAX) (Imm 65536),4%nat) /\
  decodeALU 72 37 (map B [255;255;255;67] ++ tail) =
    Some (Bin And (Reg RAX) (Imm 1140850687),4%nat) /\
  decodeALU 72 61 (map B [240;0;0;0] ++ tail) = Some (Cmp (Reg RAX) (Imm 240),4%nat) /\
  decodeALU 73 131 (B 238 :: B 1 :: tail) = Some (Bin Sub (Reg R14) (Imm 1),2%nat) /\
  decodeALU 73 131 (map B [191;24;10;0;0;71] ++ tail) =
    Some (Cmp (Mem (Addr R15 None 2584)) (Imm 71),6%nat) /\
  decodeALU 72 129 (map B [76;36;16;128;0;0;0] ++ tail) =
    Some (Bin Or (Mem (Addr RSP None 16)) (Imm 128),7%nat).
Proof. repeat split; reflexivity. Qed.

Lemma alu_multiply_shift_examples tail :
  decodeALU 72 105 (map B [219;0;0;0;60] ++ tail) =
    Some (IMul RBX (Imm 1006632960),5%nat) /\
  decodeALU 72 107 (B 192 :: B 3 :: tail) = Some (IMul RAX (Imm 3),2%nat) /\
  decodeALU 72 247 (B 225 :: tail) = Some (Mul (Reg RCX),1%nat) /\
  decodeALU 72 193 (B 238 :: B 2 :: tail) = Some (Shift Shr (Reg RSI) (CImm 2),2%nat) /\
  decodeALU 72 209 (B 224 :: tail) = Some (Shift Shl (Reg RAX) (CImm 1),1%nat) /\
  decodeALU 72 211 (B 232 :: tail) = Some (Shift Shr (Reg RAX) CLow,1%nat).
Proof. repeat split; reflexivity. Qed.

Lemma alu_signed_examples tail :
  decodeALU 72 131 (B 248 :: B 255 :: tail) = Some (Cmp (Reg RAX) (Imm (-1)),2%nat) /\
  decodeALU 72 129 (map B [196;0;0;0;128] ++ tail) =
    Some (Bin Add (Reg RSP) (Imm (-2147483648)),5%nat) /\
  decodeALU 77 107 (B 192 :: B 128 :: tail) = Some (IMul R8 (Imm (-128)),2%nat) /\
  decodeALU 72 193 (B 248 :: B 255 :: tail) = Some (Shift Sar (Reg RAX) (CImm 255),2%nat).
Proof. repeat split; reflexivity. Qed.

Lemma alu_reject_examples :
  decodeALU 64 1 [B 192] = None /\
  decodeALU 80 1 [B 192] = None /\
  decodeALU 72 137 [B 192] = None /\
  decodeALU 72 15 [B 175;B 192] = None /\
  decodeALU 73 107 [B 192;B 3] = None /\
  decodeALU 72 107 [B 0;B 3] = None /\
  decodeALU 76 131 [B 192;B 1] = None /\
  decodeALU 76 209 [B 224] = None /\
  decodeALU 76 247 [B 225] = None /\
  decodeALU 72 247 [B 232] = None /\
  decodeALU 72 193 [B 224] = None /\
  decodeALU 72 129 [B 196;B 128;B 0;B 0] = None.
Proof. repeat split; reflexivity. Qed.

End X64DecodeAlu.
Print Assumptions X64DecodeAlu.decodeALU_prefix.
Print Assumptions X64DecodeAlu.alu_register_examples.
Print Assumptions X64DecodeAlu.alu_immediate_examples.
Print Assumptions X64DecodeAlu.alu_multiply_shift_examples.
Print Assumptions X64DecodeAlu.alu_signed_examples.
Print Assumptions X64DecodeAlu.alu_reject_examples.
