(** Complete ca_f_intern_nanon, checker.s lines 111118–111187.
    PIE VA [0x2063f8,0x206529), file offset 0x2053f8 in the ELF pinned
    by X64DeclineBytes. SHA256 of the 305 bytes:
    c2774a5b697221e0e404995a30413c660f785d5796b0469d05d25be3891fa4d7. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64RomNameBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64RomNameBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64InternNanonBytes.

Definition internNanonBytes : list Z := [
  72;137;224; 73;43;71;8; 72;61;16;1;0;0; 15;130;199;132;250;255;
  72;131;236;48; 72;184;37;35;34;132;228;156;242;203; 72;137;4;36;
  72;199;199;0;0;0;0; 76;139;4;36; 73;131;238;1; 15;130;160;132;250;255;
  232;210;238;1;0; 72;137;68;36;16; 72;137;124;36;24; 76;137;68;36;32;
  76;137;76;36;40; 72;131;124;36;16;0; 116;19; 72;199;192;0;0;0;0;
  72;3;68;36;24; 233;192;0;0;0; 235;0; 73;139;135;72;168;0;0; 72;131;248;0;
  116;124; 72;199;199;1;0;0;0; 76;139;4;36; 73;131;238;1; 15;130;74;132;250;255;
  232;124;238;1;0; 72;137;68;36;16; 72;137;124;36;24; 76;137;68;36;32;
  76;137;76;36;40; 72;131;124;36;16;0; 116;19; 72;184;0;0;0;128;0;0;0;0;
  72;3;68;36;24; 235;106; 235;0; 72;199;199;1;0;0;0; 76;139;68;36;32;
  73;131;238;1; 15;130;0;132;250;255; 232;145;239;1;0; 72;137;68;36;24;
  72;184;0;0;0;128;0;0;0;0; 72;3;68;36;24; 235;55; 235;0; 72;199;199;0;0;0;0;
  76;139;68;36;32; 73;131;238;1; 15;130;205;131;250;255; 232;94;239;1;0;
  72;137;68;36;24; 72;199;192;0;0;0;0; 72;3;68;36;24; 235;7;
  72;199;192;0;0;0;0; 72;131;196;48; 195].
Definition InternNanonImage b m := BytesAt m (anonPC b) (map B internNanonBytes).
Definition internNanonOffset b i := offset (anonPC b) i.
Definition afterNanonFind b := internNanonOffset b 63.
Definition nanonFindPC b := W (b + 2249481).
Definition nanonPushPC b := W (b + 2249832).
Definition InternNanonFits b := 0 <= b /\ b + 2249832 < wordModulus.

Lemma intern_nanon_start b : internNanonOffset b 0 = anonPC b.
Proof. apply offset_zero. Qed.
Lemma intern_nanon_address b i : internNanonOffset b i = W (b + 2122744 + Z.of_nat i).
Proof. unfold internNanonOffset, anonPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma intern_nanon_addresses b : InternNanonFits b ->
  U (nanonFindPC b) = b + 2249481 /\ U (nanonPushPC b) = b + 2249832 /\
  forall i, (i <= 305)%nat -> U (internNanonOffset b i) = b + 2122744 + Z.of_nat i.
Proof.
  intros [Low High]. unfold nanonFindPC, nanonPushPC. rewrite !U_W.
  split; [apply Z.mod_small; lia|]. split; [apply Z.mod_small; lia|]. intros i Bound.
  rewrite intern_nanon_address, U_W. apply Z.mod_small; lia.
Qed.
Lemma intern_nanon_fits b : RomNameFits b -> InternNanonFits b.
Proof. unfold RomNameFits, InternNanonFits. lia. Qed.

Definition internNanonLabels b name :=
  if String.eqb name ".Lca_intern_nanon_221E" then internNanonOffset b 110
  else if String.eqb name ".Lca_intern_nanon_221X" then internNanonOffset b 110
  else if String.eqb name ".Lca_intern_nanon_2221E" then internNanonOffset b 247
  else if String.eqb name ".Lca_intern_nanon_2221X" then internNanonOffset b 247
  else if String.eqb name ".Lca_intern_nanon_2221421E" then internNanonOffset b 196
  else if String.eqb name ".Lca_intern_nanon_2221421X" then internNanonOffset b 196
  else if String.eqb name ".Lca_intern_nanon_0R" then internNanonOffset b 300
  else if String.eqb name "ca_f_nanon_find" then nanonFindPC b
  else if String.eqb name "ca_f_nanon_push" then nanonPushPC b
  else if String.eqb name "ca_exhausted" then exhaustedPC b
  else W 0.
Definition internNanonTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (internNanonLabels b name)
  then Some (op name,width) else None.

(** Two JE instructions have the same rel8 encoding, as do three JMPs
    to immediately following labels. Use the offset to select a candidate,
    then check the computed destination against its concrete address. *)
Definition nanonEqual i :=
  if Z.eqb i 89 then ".Lca_intern_nanon_221E"
  else if Z.eqb i 121 then ".Lca_intern_nanon_2221E"
  else ".Lca_intern_nanon_2221421E".
Definition nanonJump i :=
  if Z.eqb i 108 then ".Lca_intern_nanon_221X"
  else if Z.eqb i 194 then ".Lca_intern_nanon_2221421X"
  else if Z.eqb i 245 then ".Lca_intern_nanon_2221X"
  else ".Lca_intern_nanon_0R".
Definition nanonShort b p op (choose : Z -> string) delta :=
  internNanonTransfer b p 2 op (choose (U (sub p (anonPC b)))) delta.

Definition decodeInternNanon b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 61 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (Imm (modeDisp32 a c d e)),6%nat)
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      internNanonTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 72 :: 137 :: 4 :: 36 :: _ =>
      Some (Mov64 (Mem (slot RSP 0)) (RM (Reg RAX)),4%nat)
  | 76 :: 139 :: 4 :: 36 :: _ =>
      Some (Mov64 (Reg R8) (RM (Mem (slot RSP 0))),4%nat)
  | 232 :: a :: c :: d :: e :: _ =>
      let delta := modeDisp32 a c d e in
      internNanonTransfer b p 5 Call
        (if (Z.eqb delta 126674 || Z.eqb delta 126588)%bool
         then "ca_f_nanon_find" else "ca_f_nanon_push") delta
  | 72 :: 137 :: 124 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg RDI)),5%nat)
  | 116 :: disp :: _ => nanonShort b p (JumpIf CE) nanonEqual (signExtend8 disp)
  | 72 :: 3 :: 68 :: 36 :: disp :: _ =>
      Some (Bin Add (Reg RAX) (RM (Mem (slot RSP (signExtend8 disp)))),5%nat)
  | 233 :: a :: c :: d :: e :: _ =>
      internNanonTransfer b p 5 Jump ".Lca_intern_nanon_0R" (modeDisp32 a c d e)
  | 235 :: disp :: _ => nanonShort b p Jump nanonJump (signExtend8 disp)
  | 73 :: 139 :: 135 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | _ => decodeRomName b p xs
  end.

Definition internNanonFetch b m p :=
  match decodeInternNanon b p (currentBytes m p 10) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition internNanonExecutable b m := Executable (internNanonLabels b) (internNanonFetch b m).
Fixpoint internNanonRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (internNanonRun b k Q)
      (execute (internNanonExecutable b (dmem (machine s))) s)
  end.

Definition internNanonPiece i width := firstn width (skipn i (map B internNanonBytes)).
Definition InternNanonEncoding b i width op :=
  List.length (internNanonPiece i width) = width /\ (width <= 10)%nat /\
  forall rest, decodeInternNanon b (internNanonOffset b i) (internNanonPiece i width ++ rest) =
    Some (op,width).
Lemma intern_nanon_fetch b m i width op :
  InternNanonEncoding b i width op -> InternNanonImage b m ->
  internNanonFetch b m (internNanonOffset b i) = Some (op,internNanonOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (internNanonOffset b i) (internNanonPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold internNanonFetch. rewrite Window, Decode. unfold internNanonOffset. now rewrite offset_add.
Qed.
Lemma intern_nanon_step b n Q d i width op :
  InternNanonEncoding b i width op -> InternNanonImage b (dmem d) ->
  All (internNanonRun b n Q)
    (interp (internNanonLabels b) (internNanonOffset b (i+width)) op d
      (fun t => Done (State t (internNanonOffset b (i+width)))) (fun a t => Done (State t a))) ->
  internNanonRun b (Datatypes.S n) Q (State d (internNanonOffset b i)).
Proof.
  intros Decode Image Next. cbn [internNanonRun]. unfold execute, internNanonExecutable.
  cbn [fetch machine pc]. rewrite (intern_nanon_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma intern_nanon_relative b i n delta :
  W (U (internNanonOffset b i) + n + delta) =
    W (b + (2122744 + Z.of_nat i + n + delta)).
Proof.
  rewrite intern_nanon_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2122744 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma intern_nanon_transfer b i width op name delta :
  W (b + (2122744 + Z.of_nat i + Z.of_nat width + delta)) = internNanonLabels b name ->
  internNanonTransfer b (internNanonOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold internNanonTransfer. now rewrite intern_nanon_relative, At, eqb_refl. Qed.
Lemma intern_nanon_local b i width op name delta k :
  internNanonLabels b name = internNanonOffset b k ->
  Z.of_nat i + Z.of_nat width + delta = Z.of_nat k ->
  internNanonTransfer b (internNanonOffset b i) width op name delta = Some (op name,width).
Proof. intros Label Target. apply intern_nanon_transfer. rewrite Label, intern_nanon_address. f_equal. lia. Qed.

Lemma intern_nanon_delta b i : (i < 305)%nat ->
  U (sub (internNanonOffset b i) (anonPC b)) = Z.of_nat i.
Proof.
  intro Small. unfold internNanonOffset, offset. rewrite sub_unsigned, U_W.
  rewrite Zminus_mod_idemp_l by (unfold wordModulus; lia).
  replace (U (anonPC b) + Z.of_nat i - U (anonPC b)) with (Z.of_nat i) by lia.
  apply Z.mod_small. unfold wordModulus. lia.
Qed.
Lemma intern_nanon_short b i op choose delta k :
  (i < 305)%nat ->
  internNanonLabels b (choose (Z.of_nat i)) = internNanonOffset b k ->
  Z.of_nat i + 2 + delta = Z.of_nat k ->
  nanonShort b (internNanonOffset b i) op choose delta =
    Some (op (choose (Z.of_nat i)),2%nat).
Proof.
  intros Small Label Target. unfold nanonShort. rewrite intern_nanon_delta by exact Small.
  exact (intern_nanon_local b i 2 op (choose (Z.of_nat i)) delta k Label Target).
Qed.

Local Ltac intern_nanon_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac intern_nanon_literal := intern_nanon_prefix; reflexivity.
Lemma intern_nanon_op_0 b : InternNanonEncoding b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_3 b : InternNanonEncoding b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_7 b : InternNanonEncoding b 7 6 (Cmp (Reg RAX) (Imm 272)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_13 b : InternNanonEncoding b 13 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 13 6 (JumpIf CB) "ca_exhausted" (-359225) eq_refl).
Qed.
Lemma intern_nanon_op_19 b : InternNanonEncoding b 19 4 (Bin Sub (Reg RSP) (Imm 48)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_23 b : InternNanonEncoding b 23 10 (Mov64 (Reg RAX) (Imm 14695981039346656037)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_33 b : InternNanonEncoding b 33 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RAX))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_37 b : InternNanonEncoding b 37 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_44 b : InternNanonEncoding b 44 4 (Mov64 (Reg R8) (RM (Mem (slot RSP 0)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_48 b : InternNanonEncoding b 48 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_52 b : InternNanonEncoding b 52 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 52 6 (JumpIf CB) "ca_exhausted" (-359264) eq_refl).
Qed.
Lemma intern_nanon_op_58 b : InternNanonEncoding b 58 5 (Call "ca_f_nanon_find").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 58 5 Call "ca_f_nanon_find" 126674 eq_refl).
Qed.
Lemma intern_nanon_op_63 b : InternNanonEncoding b 63 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_68 b : InternNanonEncoding b 68 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RDI))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_73 b : InternNanonEncoding b 73 5 (Mov64 (Mem (slot RSP 32)) (RM (Reg R8))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_78 b : InternNanonEncoding b 78 5 (Mov64 (Mem (slot RSP 40)) (RM (Reg R9))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_83 b : InternNanonEncoding b 83 6 (Cmp (Mem (slot RSP 16)) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_89 b : InternNanonEncoding b 89 2 (JumpIf CE ".Lca_intern_nanon_221E").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 89 (JumpIf CE) nanonEqual 19 110
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_91 b : InternNanonEncoding b 91 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_98 b : InternNanonEncoding b 98 5 (Bin Add (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_103 b : InternNanonEncoding b 103 5 (Jump ".Lca_intern_nanon_0R").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_local b 103 5 Jump ".Lca_intern_nanon_0R" 192 300 eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_108 b : InternNanonEncoding b 108 2 (Jump ".Lca_intern_nanon_221X").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 108 Jump nanonJump 0 110
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_110 b : InternNanonEncoding b 110 7 (Mov64 (Reg RAX) (RM (Mem (slot R15 43080)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_117 b : InternNanonEncoding b 117 4 (Cmp (Reg RAX) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_121 b : InternNanonEncoding b 121 2 (JumpIf CE ".Lca_intern_nanon_2221E").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 121 (JumpIf CE) nanonEqual 124 247
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_123 b : InternNanonEncoding b 123 7 (Mov64 (Reg RDI) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_130 b : InternNanonEncoding b 130 4 (Mov64 (Reg R8) (RM (Mem (slot RSP 0)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_134 b : InternNanonEncoding b 134 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_138 b : InternNanonEncoding b 138 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 138 6 (JumpIf CB) "ca_exhausted" (-359350) eq_refl).
Qed.
Lemma intern_nanon_op_144 b : InternNanonEncoding b 144 5 (Call "ca_f_nanon_find").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 144 5 Call "ca_f_nanon_find" 126588 eq_refl).
Qed.
Lemma intern_nanon_op_149 b : InternNanonEncoding b 149 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_154 b : InternNanonEncoding b 154 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RDI))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_159 b : InternNanonEncoding b 159 5 (Mov64 (Mem (slot RSP 32)) (RM (Reg R8))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_164 b : InternNanonEncoding b 164 5 (Mov64 (Mem (slot RSP 40)) (RM (Reg R9))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_169 b : InternNanonEncoding b 169 6 (Cmp (Mem (slot RSP 16)) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_175 b : InternNanonEncoding b 175 2 (JumpIf CE ".Lca_intern_nanon_2221421E").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 175 (JumpIf CE) nanonEqual 19 196
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_177 b : InternNanonEncoding b 177 10 (Mov64 (Reg RAX) (Imm 2147483648)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_187 b : InternNanonEncoding b 187 5 (Bin Add (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_192 b : InternNanonEncoding b 192 2 (Jump ".Lca_intern_nanon_0R").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 192 Jump nanonJump 106 300
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_194 b : InternNanonEncoding b 194 2 (Jump ".Lca_intern_nanon_2221421X").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 194 Jump nanonJump 0 196
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_196 b : InternNanonEncoding b 196 7 (Mov64 (Reg RDI) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_203 b : InternNanonEncoding b 203 5 (Mov64 (Reg R8) (RM (Mem (slot RSP 32)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_208 b : InternNanonEncoding b 208 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_212 b : InternNanonEncoding b 212 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 212 6 (JumpIf CB) "ca_exhausted" (-359424) eq_refl).
Qed.
Lemma intern_nanon_op_218 b : InternNanonEncoding b 218 5 (Call "ca_f_nanon_push").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 218 5 Call "ca_f_nanon_push" 126865 eq_refl).
Qed.
Lemma intern_nanon_op_223 b : InternNanonEncoding b 223 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RAX))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_228 b : InternNanonEncoding b 228 10 (Mov64 (Reg RAX) (Imm 2147483648)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_238 b : InternNanonEncoding b 238 5 (Bin Add (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_243 b : InternNanonEncoding b 243 2 (Jump ".Lca_intern_nanon_0R").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 243 Jump nanonJump 55 300
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_245 b : InternNanonEncoding b 245 2 (Jump ".Lca_intern_nanon_2221X").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 245 Jump nanonJump 0 247
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_247 b : InternNanonEncoding b 247 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_254 b : InternNanonEncoding b 254 5 (Mov64 (Reg R8) (RM (Mem (slot RSP 32)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_259 b : InternNanonEncoding b 259 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_263 b : InternNanonEncoding b 263 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 263 6 (JumpIf CB) "ca_exhausted" (-359475) eq_refl).
Qed.
Lemma intern_nanon_op_269 b : InternNanonEncoding b 269 5 (Call "ca_f_nanon_push").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_transfer b 269 5 Call "ca_f_nanon_push" 126814 eq_refl).
Qed.
Lemma intern_nanon_op_274 b : InternNanonEncoding b 274 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RAX))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_279 b : InternNanonEncoding b 279 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_286 b : InternNanonEncoding b 286 5 (Bin Add (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_291 b : InternNanonEncoding b 291 2 (Jump ".Lca_intern_nanon_0R").
Proof.
  intern_nanon_prefix.
  exact (intern_nanon_short b 291 Jump nanonJump 7 300
    ltac:(lia) eq_refl eq_refl).
Qed.
Lemma intern_nanon_op_293 b : InternNanonEncoding b 293 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_300 b : InternNanonEncoding b 300 4 (Bin Add (Reg RSP) (Imm 48)).
Proof. intern_nanon_literal. Qed.
Lemma intern_nanon_op_304 b : InternNanonEncoding b 304 1 Ret.
Proof. intern_nanon_literal. Qed.

End X64InternNanonBytes.
Print Assumptions X64InternNanonBytes.intern_nanon_step.
Print Assumptions X64InternNanonBytes.intern_nanon_op_23.
Print Assumptions X64InternNanonBytes.intern_nanon_op_58.
Print Assumptions X64InternNanonBytes.intern_nanon_op_89.
Print Assumptions X64InternNanonBytes.intern_nanon_op_175.
Print Assumptions X64InternNanonBytes.intern_nanon_op_269.
Print Assumptions X64InternNanonBytes.intern_nanon_op_304.
