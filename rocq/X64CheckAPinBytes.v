(** ca_f_check_a after cap_check and through its CALL of presize_tables.
    checker.s lines 49938–49971, PIE VA [0x1c24e1,0x1c2592), file offset
    0x1c14e1 in the ELF pinned by X64DeclineBytes. The 177-byte SHA256 is
    a112eaa2ee91fb9bb9b47d82252a9ec5d7ab8407f235a5de304fee3b3e306cbf.
    All 30 instructions are covered, including both forward JMPs. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckACapBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckACapBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckAPinBytes.

Definition checkAPinBytes : list Z := [
  72;137;68;36;16; 72;199;68;36;40;0;0;0;0; 72;199;68;36;40;0;0;0;0;
  72;199;68;36;40;0;0;0;0; 72;199;68;36;40;0;0;0;0;
  73;129;191;208;5;0;0;127;83;0;0; 115;7; 233;191;195;254;255; 235;101;
  72;129;124;36;40;127;83;0;0; 115;81; 72;139;68;36;40;
  73;59;135;208;5;0;0; 15;131;160;195;254;255; 73;139;79;24;
  72;15;182;4;1; 72;139;76;36;40; 72;129;249;127;83;0;0;
  15;131;133;195;254;255; 73;15;182;140;15;3;84;0;0;
  72;57;200; 15;133;115;195;254;255; 72;131;68;36;40;1;
  73;131;238;1; 15;130;90;195;254;255; 235;164;
  72;199;68;36;16;0;0;0;0; 73;131;238;1; 15;130;69;195;254;255;
  232;167;52;8;0].
Definition PinImage b m := BytesAt m (afterCapCall b) (map B checkAPinBytes).
Definition pinOffset b i := offset (afterCapCall b) i.
Definition pinErrorPC b := W (b + 1763547).
Definition presizePC b := W (b + 2382393).
Definition PinFits b := 0 <= b /\ b + 2382393 < wordModulus.

Lemma pin_start b : pinOffset b 0 = afterCapCall b.
Proof. apply offset_zero. Qed.
Lemma pin_address b i : pinOffset b i = W (b + 1844449 + Z.of_nat i).
Proof.
  unfold pinOffset, afterCapCall. rewrite cap_address. unfold offset.
  rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma pin_addresses b : PinFits b ->
  U (pinErrorPC b) = b + 1763547 /\ U (presizePC b) = b + 2382393 /\
  forall i, (i <= 177)%nat -> U (pinOffset b i) = b + 1844449 + Z.of_nat i.
Proof.
  intros [Low High]. unfold pinErrorPC, presizePC. rewrite !U_W.
  split; [apply Z.mod_small; lia|split; [apply Z.mod_small; lia|]].
  intros i Bound. rewrite pin_address, U_W. apply Z.mod_small; lia.
Qed.

Definition pinLabels b name :=
  if String.eqb name ".Lca_check_a_2122E" then pinOffset b 61
  else if String.eqb name ".Lca_check_a_2122521H" then pinOffset b 61
  else if String.eqb name ".Lca_check_a_2122521X" then pinOffset b 153
  else if String.eqb name ".Lca_check_a_2122X" then pinOffset b 162
  else if String.eqb name "ca_error" then pinErrorPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b
  else if String.eqb name "ca_f_presize_tables" then presizePC b
  else W 0.

(** The two pairs of short branches use the displacement to select a
    candidate label. All transfers additionally have to match the actual
    address computed from the current PC, width and signed displacement. *)
Definition pinTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (pinLabels b name)
  then Some (op name,width) else None.

Definition decodeCheckAPin b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 137 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg RAX)),5%nat)
  | 72 :: 199 :: 68 :: 36 :: disp :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (Imm (modeDisp32 a c d e)),9%nat)
  | 73 :: 129 :: 191 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Cmp (Mem (slot R15 (modeDisp32 a c d e))) (Imm (modeDisp32 f g h i)),11%nat)
  | 115 :: disp :: _ =>
      pinTransfer b p 2 (JumpIf CAE)
        (if Z.eqb disp 7 then ".Lca_check_a_2122E" else ".Lca_check_a_2122521X")
        (signExtend8 disp)
  | 233 :: a :: c :: d :: e :: _ =>
      pinTransfer b p 5 Jump "ca_error" (modeDisp32 a c d e)
  | 235 :: disp :: _ =>
      pinTransfer b p 2 Jump
        (if Z.eqb disp 101 then ".Lca_check_a_2122X" else ".Lca_check_a_2122521H")
        (signExtend8 disp)
  | 72 :: 129 :: 124 :: 36 :: disp :: a :: c :: d :: e :: _ =>
      Some (Cmp (Mem (slot RSP (signExtend8 disp))) (Imm (modeDisp32 a c d e)),9%nat)
  | 72 :: 139 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 73 :: 59 :: 135 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 15 :: 131 :: a :: c :: d :: e :: _ =>
      pinTransfer b p 6 (JumpIf CAE) "ca_error" (modeDisp32 a c d e)
  | 73 :: 139 :: 79 :: disp :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (slot R15 (signExtend8 disp)))),4%nat)
  | 72 :: 15 :: 182 :: 4 :: 1 :: _ =>
      Some (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0),5%nat)
  | 72 :: 139 :: 76 :: 36 :: disp :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 72 :: 129 :: 249 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RCX) (Imm (modeDisp32 a c d e)),7%nat)
  | 73 :: 15 :: 182 :: 140 :: 15 :: a :: c :: d :: e :: _ =>
      Some (MovZX8 RCX (Addr R15 (Some (RCX,Sc1)) (modeDisp32 a c d e)),9%nat)
  | 72 :: 57 :: 200 :: _ => Some (Cmp (Reg RAX) (RM (Reg RCX)),3%nat)
  | 15 :: 133 :: a :: c :: d :: e :: _ =>
      pinTransfer b p 6 (JumpIf CNE) "ca_error" (modeDisp32 a c d e)
  | 72 :: 131 :: 68 :: 36 :: disp :: imm :: _ =>
      Some (Bin Add (Mem (slot RSP (signExtend8 disp))) (Imm (signExtend8 imm)),6%nat)
  | 73 :: 131 :: 238 :: imm :: _ =>
      Some (Bin Sub (Reg R14) (Imm (signExtend8 imm)),4%nat)
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      pinTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 232 :: a :: c :: d :: e :: _ =>
      pinTransfer b p 5 Call "ca_f_presize_tables" (modeDisp32 a c d e)
  | _ => None
  end.

Definition pinFetch b m p :=
  match decodeCheckAPin b p (currentBytes m p 11) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition pinExecutable b m := Executable (pinLabels b) (pinFetch b m).
Fixpoint pinRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (pinRun b k Q)
      (execute (pinExecutable b (dmem (machine s))) s)
  end.

Definition pinPiece i width := firstn width (skipn i (map B checkAPinBytes)).
Definition PinEncoding b i width op :=
  List.length (pinPiece i width) = width /\ (width <= 11)%nat /\
  forall rest, decodeCheckAPin b (pinOffset b i) (pinPiece i width ++ rest) =
    Some (op,width).
Lemma pin_fetch b m i width op : PinEncoding b i width op -> PinImage b m ->
  pinFetch b m (pinOffset b i) = Some (op,pinOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (pinOffset b i) (pinPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 11 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold pinFetch. rewrite Window, Decode. unfold pinOffset. now rewrite offset_add.
Qed.
Lemma pin_step b n Q d i width op : PinEncoding b i width op -> PinImage b (dmem d) ->
  All (pinRun b n Q)
    (interp (pinLabels b) (pinOffset b (i+width)) op d
      (fun t => Done (State t (pinOffset b (i+width)))) (fun a t => Done (State t a))) ->
  pinRun b (Datatypes.S n) Q (State d (pinOffset b i)).
Proof.
  intros Decode Image Next. cbn [pinRun]. unfold execute, pinExecutable.
  cbn [fetch machine pc]. rewrite (pin_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma pin_relative b i n delta :
  W (U (pinOffset b i) + n + delta) =
    W (b + (1844449 + Z.of_nat i + n + delta)).
Proof.
  rewrite pin_address, U_W.
  rewrite <- (Z.add_assoc ((b + 1844449 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma pin_transfer b i width op name delta :
  W (b + (1844449 + Z.of_nat i + Z.of_nat width + delta)) = pinLabels b name ->
  pinTransfer b (pinOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold pinTransfer. now rewrite pin_relative, At, eqb_refl. Qed.
Lemma pin_local b i width op name delta k :
  pinLabels b name = pinOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  pinTransfer b (pinOffset b i) width op name delta = Some (op name,width).
Proof. intros Label Target. apply pin_transfer. rewrite Label, pin_address. f_equal. lia. Qed.

Local Ltac pin_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac pin_literal := pin_prefix; reflexivity.
Lemma pin_op_0 b : PinEncoding b 0 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. pin_literal. Qed.
Lemma pin_op_5 b : PinEncoding b 5 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof. pin_literal. Qed.
Lemma pin_op_14 b : PinEncoding b 14 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof. pin_literal. Qed.
Lemma pin_op_23 b : PinEncoding b 23 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof. pin_literal. Qed.
Lemma pin_op_32 b : PinEncoding b 32 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof. pin_literal. Qed.
Lemma pin_op_41 b : PinEncoding b 41 11 (Cmp (Mem (slot R15 1488)) (Imm 21375)).
Proof. pin_literal. Qed.
Lemma pin_op_52 b : PinEncoding b 52 2 (JumpIf CAE ".Lca_check_a_2122E").
Proof.
  pin_prefix.
  exact (pin_local b 52 2 (JumpIf CAE) ".Lca_check_a_2122E" 7 61 eq_refl eq_refl).
Qed.
Lemma pin_op_54 b : PinEncoding b 54 5 (Jump "ca_error").
Proof.
  pin_prefix.
  exact (pin_transfer b 54 5 Jump "ca_error" (-80961) eq_refl).
Qed.
Lemma pin_op_59 b : PinEncoding b 59 2 (Jump ".Lca_check_a_2122X").
Proof.
  pin_prefix.
  exact (pin_local b 59 2 Jump ".Lca_check_a_2122X" 101 162 eq_refl eq_refl).
Qed.
Lemma pin_op_61 b : PinEncoding b 61 9 (Cmp (Mem (slot RSP 40)) (Imm 21375)).
Proof. pin_literal. Qed.
Lemma pin_op_70 b : PinEncoding b 70 2 (JumpIf CAE ".Lca_check_a_2122521X").
Proof.
  pin_prefix.
  exact (pin_local b 70 2 (JumpIf CAE) ".Lca_check_a_2122521X" 81 153 eq_refl eq_refl).
Qed.
Lemma pin_op_72 b : PinEncoding b 72 5 (Mov64 (Reg RAX) (RM (Mem (slot RSP 40)))).
Proof. pin_literal. Qed.
Lemma pin_op_77 b : PinEncoding b 77 7 (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof. pin_literal. Qed.
Lemma pin_op_84 b : PinEncoding b 84 6 (JumpIf CAE "ca_error").
Proof.
  pin_prefix.
  exact (pin_transfer b 84 6 (JumpIf CAE) "ca_error" (-80992) eq_refl).
Qed.
Lemma pin_op_90 b : PinEncoding b 90 4 (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof. pin_literal. Qed.
Lemma pin_op_94 b : PinEncoding b 94 5 (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0)).
Proof. pin_literal. Qed.
Lemma pin_op_99 b : PinEncoding b 99 5 (Mov64 (Reg RCX) (RM (Mem (slot RSP 40)))).
Proof. pin_literal. Qed.
Lemma pin_op_104 b : PinEncoding b 104 7 (Cmp (Reg RCX) (Imm 21375)).
Proof. pin_literal. Qed.
Lemma pin_op_111 b : PinEncoding b 111 6 (JumpIf CAE "ca_error").
Proof.
  pin_prefix.
  exact (pin_transfer b 111 6 (JumpIf CAE) "ca_error" (-81019) eq_refl).
Qed.
Lemma pin_op_117 b : PinEncoding b 117 9 (MovZX8 RCX (Addr R15 (Some (RCX,Sc1)) 21507)).
Proof. pin_literal. Qed.
Lemma pin_op_126 b : PinEncoding b 126 3 (Cmp (Reg RAX) (RM (Reg RCX))).
Proof. pin_literal. Qed.
Lemma pin_op_129 b : PinEncoding b 129 6 (JumpIf CNE "ca_error").
Proof.
  pin_prefix.
  exact (pin_transfer b 129 6 (JumpIf CNE) "ca_error" (-81037) eq_refl).
Qed.
Lemma pin_op_135 b : PinEncoding b 135 6 (Bin Add (Mem (slot RSP 40)) (Imm 1)).
Proof. pin_literal. Qed.
Lemma pin_op_141 b : PinEncoding b 141 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. pin_literal. Qed.
Lemma pin_op_145 b : PinEncoding b 145 6 (JumpIf CB "ca_exhausted").
Proof.
  pin_prefix.
  exact (pin_transfer b 145 6 (JumpIf CB) "ca_exhausted" (-81062) eq_refl).
Qed.
Lemma pin_op_151 b : PinEncoding b 151 2 (Jump ".Lca_check_a_2122521H").
Proof.
  pin_prefix.
  exact (pin_local b 151 2 Jump ".Lca_check_a_2122521H" (-92) 61 eq_refl eq_refl).
Qed.
Lemma pin_op_153 b : PinEncoding b 153 9 (Mov64 (Mem (slot RSP 16)) (Imm 0)).
Proof. pin_literal. Qed.
Lemma pin_op_162 b : PinEncoding b 162 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. pin_literal. Qed.
Lemma pin_op_166 b : PinEncoding b 166 6 (JumpIf CB "ca_exhausted").
Proof.
  pin_prefix.
  exact (pin_transfer b 166 6 (JumpIf CB) "ca_exhausted" (-81083) eq_refl).
Qed.
Lemma pin_op_172 b : PinEncoding b 172 5 (Call "ca_f_presize_tables").
Proof.
  pin_prefix.
  exact (pin_transfer b 172 5 Call "ca_f_presize_tables" 537767 eq_refl).
Qed.
End X64CheckAPinBytes.
Print Assumptions X64CheckAPinBytes.pin_step.
Print Assumptions X64CheckAPinBytes.pin_op_52.
Print Assumptions X64CheckAPinBytes.pin_op_151.
Print Assumptions X64CheckAPinBytes.pin_op_172.
