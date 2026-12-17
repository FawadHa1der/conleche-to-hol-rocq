(** Pinned checker.s lines 111702--111707, VA [0x206e34,0x206e55),
    file offset 0x205e34. The 33 bytes have SHA-256
    ba6b8a014e128f39b61c9760e8d0279956cf5317a9f894eb20659bc7d6e1e89b.
    Both backwards displacements are checked against the relocated PCs.
    Instruction fetches refer to the current memory after each step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternEntryBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink X64RomMappedChunk
  X64InternalImage AguaLCheckerImage X64CheckerGroup022 X64RomPairBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternEntryBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk
  X64InternalImage AguaLCheckerImage X64RomPairBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomLsBytes.

Definition lsOctets : list Z :=
  [72;137;4;36; 72;199;199;0;0;0;0; 73;199;192;0;0;0;0; 73;131;238;1;
   15;130;130;122;250;255; 232;164;240;255;255].
Definition lsPC b i := offset (afterPair b) i.
Definition afterLs b := lsPC b 33.
Definition internLsPC b := W (b + 2121465).
Definition LsImage b m := BytesAt m (afterPair b) (map B lsOctets).

Lemma ls_address b i : lsPC b i = W (b + 2125364 + Z.of_nat i).
Proof. unfold lsPC, offset. rewrite after_pair_address, U_W, W_add_mod. reflexivity. Qed.
Lemma after_ls_address b : afterLs b = W (b + 2125397).
Proof. unfold afterLs. rewrite ls_address. f_equal. lia. Qed.

Lemma ls_piece :
  firstn 33 (skipn 887 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B lsOctets.
Proof.
  change (firstn 33 (skipn 887 (List.concat X64CheckerBytes0223.rows)) = map B lsOctets).
  vm_compute. reflexivity.
Qed.

Local Opaque checkerText.
Theorem ls_image b m :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) m -> LsImage b m.
Proof.
  intros Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 887 33 (pair_chunk b m Text)) as Piece.
  assert (Start : offset (W (2124477+b)) 887 = afterPair b).
  { rewrite after_pair_address. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, ls_piece in Piece. exact Piece.
Qed.

Definition lsPiece i width := firstn width (skipn i (map B lsOctets)).
Definition LsRow b i width target op :=
  List.length (lsPiece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (lsPC b i)
    (lsPiece i width) = Some (op,width).

Lemma ls_step {b i width target op n Q} d :
  LsRow b i width target op -> LsImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (lsPC b (i+width)) op d
      (fun t => Done (State t (lsPC b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (lsPC b i)).
Proof.
  intros [Size [Width Dec]] Image Next.
  assert (Bytes : BytesAt (dmem d) (lsPC b i) (lsPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (lsPC b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (lsPC b i) width = lsPC b (i+width)).
  { unfold lsPC. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Lemma ls_rel b i width z :
  add (offset (lsPC b i) width) (W z) =
    W (b + 2125364 + Z.of_nat i + Z.of_nat width + z).
Proof.
  unfold add, offset.
  rewrite (U_W (U (lsPC b i) + Z.of_nat width)), (U_W z), W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z).
  rewrite ls_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2125364 + Z.of_nat i) mod wordModulus) (Z.of_nat width) z),
    W_add_mod. f_equal. lia.
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma ls_op_0 b : LsRow b 0 4 (W 0) (putLocal 0 RAX).
Proof. shape. reflexivity. Qed.
Lemma ls_op_4 b : LsRow b 4 7 (W 0) (Mov64 (Reg RDI) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma ls_op_11 b : LsRow b 11 7 (W 0) (Mov64 (Reg R8) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma ls_op_18 b : LsRow b 18 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma ls_op_22 b : LsRow b 22 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (lsPC b 22) 6) (W (-361854))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (lsPC b 22) 6) (W (-361854)) = exhaustedPC b).
  { rewrite ls_rel. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma ls_op_28 b : LsRow b 28 5 (internLsPC b) (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (lsPC b 28) 5) (W (-3932))) (internLsPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (lsPC b 28) 5) (W (-3932)) = internLsPC b).
  { rewrite ls_rel. unfold internLsPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64RomLsBytes.
