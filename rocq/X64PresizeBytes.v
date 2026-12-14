(** First straight-line block of ca_f_presize_tables, through the LEA
    computing RBX and before the copy to R12. checker.s lines 168879–168901,
    PIE VA [0x245a39,0x245a8c), file offset 0x244a39. The SHA256 of the
    83 bytes in the pinned ELF is
    d26e3dd9981ea4c29a7b6cfeecc3be79bf5ce728bf99e1dfb20781e26d0c3a42.
    The seven shifts and six ORs leave undefined flag choices to interp. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes
  AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes
  AguaLCompilerLeaf.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PresizeBytes.

Definition presizeBytes : list Z := [
  72;131;236;40; 77;139;167;200;5;0;0; 73;193;236;6; 77;141;108;36;255;
  76;137;232; 72;209;232;    73;9;197;
  76;137;232; 72;193;232;2;  73;9;197;
  76;137;232; 72;193;232;4;  73;9;197;
  76;137;232; 72;193;232;8;  73;9;197;
  76;137;232; 72;193;232;16; 73;9;197;
  76;137;232; 72;193;232;32; 73;9;197;
  73;141;93;1].
Definition PresizeImage b m := BytesAt m (presizePC b) (map B presizeBytes).
Definition presizeOffset b i := offset (presizePC b) i.
Definition PresizeFits b := 0 <= b /\ b + 2382476 < wordModulus.

Lemma presize_start b : presizeOffset b 0 = presizePC b.
Proof. apply offset_zero. Qed.
Lemma presize_address b i : presizeOffset b i = W (b + 2382393 + Z.of_nat i).
Proof. unfold presizeOffset, presizePC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma presize_unsigned b i : PresizeFits b -> (i <= 83)%nat ->
  U (presizeOffset b i) = b + 2382393 + Z.of_nat i.
Proof.
  intros [Low High] Bound. rewrite presize_address, U_W. apply Z.mod_small; lia.
Qed.

(** The first LEA has a SIB byte with no index and extended base R12.
    The D1 form of SHR takes the implicit count 1. The C1 form takes
    an unsigned immediate, which the scalar semantics masks to six bits. *)
Definition decodePresize (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 131 :: 236 :: imm :: _ =>
      Some (Bin Sub (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 77 :: 139 :: 167 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R12) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 73 :: 193 :: 236 :: count :: _ =>
      Some (Shift Shr (Reg R12) (CImm count),4%nat)
  | 77 :: 141 :: 108 :: 36 :: disp :: _ =>
      Some (Lea R13 (slot R12 (signExtend8 disp)),5%nat)
  | 76 :: 137 :: 232 :: _ => Some (Mov64 (Reg RAX) (RM (Reg R13)),3%nat)
  | 72 :: 209 :: 232 :: _ => Some (Shift Shr (Reg RAX) (CImm 1),3%nat)
  | 72 :: 193 :: 232 :: count :: _ =>
      Some (Shift Shr (Reg RAX) (CImm count),4%nat)
  | 73 :: 9 :: 197 :: _ => Some (Bin Or (Reg R13) (RM (Reg RAX)),3%nat)
  | 73 :: 141 :: 93 :: disp :: _ =>
      Some (Lea RBX (slot R13 (signExtend8 disp)),4%nat)
  | _ => None
  end.

Definition presizeFetch m p :=
  match decodePresize (currentBytes m p 7) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition presizeLabels := pinLabels.
Definition presizeExecutable b m := Executable (presizeLabels b) (presizeFetch m).
Fixpoint presizeRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (presizeRun b k Q)
      (execute (presizeExecutable b (dmem (machine s))) s)
  end.

Definition presizePiece i width := firstn width (skipn i (map B presizeBytes)).
(** Each encoding is position independent. Its fallthrough address
    is computed from the current instruction address. *)
Definition PresizeEncoding b i width op :=
  List.length (presizePiece i width) = width /\ (width <= 7)%nat /\
  offset (presizeOffset b i) width = presizeOffset b (i+width) /\
  forall rest, decodePresize (presizePiece i width ++ rest) = Some (op,width).

Lemma presize_fetch b m i width op :
  PresizeEncoding b i width op -> PresizeImage b m ->
  presizeFetch m (presizeOffset b i) = Some (op,presizeOffset b (i+width)).
Proof.
  intros [Size [Width [Next Decode]]] Image.
  assert (Bytes : BytesAt m (presizeOffset b i) (presizePiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 7 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold presizeFetch. now rewrite Window, Decode, Next.
Qed.

Lemma presize_step b n Q d i width op :
  PresizeEncoding b i width op -> PresizeImage b (dmem d) ->
  All (presizeRun b n Q)
    (interp (presizeLabels b) (presizeOffset b (i+width)) op d
      (fun t => Done (State t (presizeOffset b (i+width)))) (fun a t => Done (State t a))) ->
  presizeRun b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros Decode Image Next. cbn [presizeRun]. unfold execute, presizeExecutable.
  cbn [fetch machine pc]. rewrite (presize_fetch b _ i width op Decode Image). exact Next.
Qed.

Local Ltac presize_literal :=
  split; [reflexivity|split; [lia|split; [unfold presizeOffset; apply offset_add|intro rest; reflexivity]]].

Lemma presize_op_0 b : PresizeEncoding b 0 4 (Bin Sub (Reg RSP) (Imm 40)).
Proof. presize_literal. Qed.
Lemma presize_op_4 b : PresizeEncoding b 4 7 (Mov64 (Reg R12) (RM (Mem (slot R15 1480)))).
Proof. presize_literal. Qed.
Lemma presize_op_11 b : PresizeEncoding b 11 4 (Shift Shr (Reg R12) (CImm 6)).
Proof. presize_literal. Qed.
Lemma presize_op_15 b : PresizeEncoding b 15 5 (Lea R13 (slot R12 (-1))).
Proof. presize_literal. Qed.
Lemma presize_op_20 b : PresizeEncoding b 20 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_23 b : PresizeEncoding b 23 3 (Shift Shr (Reg RAX) (CImm 1)).
Proof. presize_literal. Qed.
Lemma presize_op_26 b : PresizeEncoding b 26 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_29 b : PresizeEncoding b 29 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_32 b : PresizeEncoding b 32 4 (Shift Shr (Reg RAX) (CImm 2)).
Proof. presize_literal. Qed.
Lemma presize_op_36 b : PresizeEncoding b 36 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_39 b : PresizeEncoding b 39 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_42 b : PresizeEncoding b 42 4 (Shift Shr (Reg RAX) (CImm 4)).
Proof. presize_literal. Qed.
Lemma presize_op_46 b : PresizeEncoding b 46 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_49 b : PresizeEncoding b 49 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_52 b : PresizeEncoding b 52 4 (Shift Shr (Reg RAX) (CImm 8)).
Proof. presize_literal. Qed.
Lemma presize_op_56 b : PresizeEncoding b 56 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_59 b : PresizeEncoding b 59 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_62 b : PresizeEncoding b 62 4 (Shift Shr (Reg RAX) (CImm 16)).
Proof. presize_literal. Qed.
Lemma presize_op_66 b : PresizeEncoding b 66 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_69 b : PresizeEncoding b 69 3 (Mov64 (Reg RAX) (RM (Reg R13))).
Proof. presize_literal. Qed.
Lemma presize_op_72 b : PresizeEncoding b 72 4 (Shift Shr (Reg RAX) (CImm 32)).
Proof. presize_literal. Qed.
Lemma presize_op_76 b : PresizeEncoding b 76 3 (Bin Or (Reg R13) (RM (Reg RAX))).
Proof. presize_literal. Qed.
Lemma presize_op_79 b : PresizeEncoding b 79 4 (Lea RBX (slot R13 1)).
Proof. presize_literal. Qed.
End X64PresizeBytes.
Print Assumptions X64PresizeBytes.presize_step.
Print Assumptions X64PresizeBytes.presize_op_4.
Print Assumptions X64PresizeBytes.presize_op_15.
Print Assumptions X64PresizeBytes.presize_op_79.
