(** ca_f_check_a up to and including its direct CALL of ca_f_cap_check.
    checker.s lines 49929-49937, PIE VA [0x1c24b7,0x1c24e1), file offset
    0x1c14b7. SHA256 of these 42 bytes in the ELF pinned by X64DeclineBytes
    is 2b4bf9437116f39d7ab20cc5d87928c0513f7f692717b06ae4da6fcb3dc4763e.
    The callee begins at 0x1bdb7f. Its body has yet to execute. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckACapBytes.

Definition checkACapBytes : list Z := [
  72;137;224; 73;43;71;8; 72;61;128;0;0;0; 15;130;8;196;254;255;
  72;131;236;56; 72;137;60;36; 73;131;238;1; 15;130;246;195;254;255;
  232;158;182;255;255].
Definition CapImage b m := BytesAt m (checkAPC b) (map B checkACapBytes).
Definition capOffset b i := offset (checkAPC b) i.
Definition capPC b := W (b + 1825663).
Definition afterCapCall b := capOffset b 42.
Definition CapFits b := 0 <= b /\ b + 1844449 < wordModulus.

Lemma cap_start b : capOffset b 0 = checkAPC b.
Proof. apply offset_zero. Qed.
Lemma cap_address b i : capOffset b i = W (b + 1844407 + Z.of_nat i).
Proof. unfold capOffset, checkAPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma cap_addresses b : CapFits b ->
  U (capPC b) = b + 1825663 /\ U (afterCapCall b) = b + 1844449.
Proof.
  intros [Lo Hi]. split.
  - unfold capPC. rewrite U_W. apply Z.mod_small. lia.
  - unfold afterCapCall. rewrite cap_address, U_W.
    change ((b + 1844407 + 42) mod wordModulus = b + 1844449).
    rewrite Z.mod_small by lia. lia.
Qed.

(** The shared decoder handles the stack distance calculation, both SUBs
    and both rel32 JB instructions. The new encodings are CMP RAX,imm32,
    a MOV with SIB byte 0x24 (no index, base RSP), and CALL rel32. *)
Definition capLabels b name :=
  if String.eqb name "ca_f_cap_check" then capPC b else checkModeLabels b name.
Definition capCall b target :=
  if eqb target (capPC b) then Some (Call "ca_f_cap_check",5%nat) else None.
Definition decodeCheckACap b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 61 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (Imm (modeDisp32 a c d e)),6%nat)
  | 72 :: 137 :: 60 :: 36 :: _ =>
      Some (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI)),4%nat)
  | 232 :: a :: c :: d :: e :: _ => capCall b (W (U p + 5 + modeDisp32 a c d e))
  | _ => decodeCheckMode b p xs
  end.
Definition capFetch b m p :=
  match decodeCheckACap b p (currentBytes m p 8) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition capExecutable b m := Executable (capLabels b) (capFetch b m).
Fixpoint capRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (capRun b k Q)
      (execute (capExecutable b (dmem (machine s))) s)
  end.

Definition capPiece i width := firstn width (skipn i (map B checkACapBytes)).
Definition CapEncoding b i width op :=
  List.length (capPiece i width) = width /\ (width <= 8)%nat /\
  forall rest, decodeCheckACap b (capOffset b i) (capPiece i width ++ rest) =
    Some (op,width).
Lemma cap_fetch b m i width op : CapEncoding b i width op -> CapImage b m ->
  capFetch b m (capOffset b i) = Some (op,capOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (capOffset b i) (capPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 8 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold capFetch. rewrite Window, Decode. unfold capOffset. now rewrite offset_add.
Qed.
Lemma cap_step b n Q d i width op : CapEncoding b i width op -> CapImage b (dmem d) ->
  All (capRun b n Q)
    (interp (capLabels b) (capOffset b (i+width)) op d
      (fun t => Done (State t (capOffset b (i+width)))) (fun a t => Done (State t a))) ->
  capRun b (Datatypes.S n) Q (State d (capOffset b i)).
Proof.
  intros Decode Image Next. cbn [capRun]. unfold execute, capExecutable.
  cbn [fetch machine pc]. rewrite (cap_fetch b _ i width op Decode Image). exact Next.
Qed.
Lemma cap_relative b i n delta :
  W (U (capOffset b i) + n + delta) =
    W (b + (1844407 + Z.of_nat i + n + delta)).
Proof.
  rewrite cap_address, U_W.
  rewrite <- (Z.add_assoc ((b + 1844407 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.

Local Ltac cap_literal := split; [reflexivity|split; [lia|intro rest; reflexivity]].
Lemma cap_op_0 b : CapEncoding b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. cap_literal. Qed.
Lemma cap_op_3 b : CapEncoding b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. cap_literal. Qed.
Lemma cap_op_7 b : CapEncoding b 7 6 (Cmp (Reg RAX) (Imm 128)).
Proof. cap_literal. Qed.
Lemma cap_op_13 b : CapEncoding b 13 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [reflexivity|split; [lia|intro rest]].
  change (modeBelow b (W (U (capOffset b 13) + 6 + (-80888))) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite cap_relative.
  change (modeBelow b (exhaustedPC b) = Some (JumpIf CB "ca_exhausted",6%nat)).
  unfold modeBelow. now rewrite eqb_refl.
Qed.
Lemma cap_op_19 b : CapEncoding b 19 4 (Bin Sub (Reg RSP) (Imm 56)).
Proof. cap_literal. Qed.
Lemma cap_op_23 b : CapEncoding b 23 4 (Mov64 (Mem (slot RSP 0)) (RM (Reg RDI))).
Proof. cap_literal. Qed.
Lemma cap_op_27 b : CapEncoding b 27 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. cap_literal. Qed.
Lemma cap_op_31 b : CapEncoding b 31 6 (JumpIf CB "ca_exhausted").
Proof.
  split; [reflexivity|split; [lia|intro rest]].
  change (modeBelow b (W (U (capOffset b 31) + 6 + (-80906))) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite cap_relative.
  change (modeBelow b (exhaustedPC b) = Some (JumpIf CB "ca_exhausted",6%nat)).
  unfold modeBelow. now rewrite eqb_refl.
Qed.
Lemma cap_op_37 b : CapEncoding b 37 5 (Call "ca_f_cap_check").
Proof.
  split; [reflexivity|split; [lia|intro rest]].
  change (capCall b (W (U (capOffset b 37) + 5 + (-18786))) =
    Some (Call "ca_f_cap_check",5%nat)).
  rewrite cap_relative.
  change (capCall b (capPC b) = Some (Call "ca_f_cap_check",5%nat)).
  unfold capCall. now rewrite eqb_refl.
Qed.
End X64CheckACapBytes.
Print Assumptions X64CheckACapBytes.cap_step.
Print Assumptions X64CheckACapBytes.cap_op_37.
