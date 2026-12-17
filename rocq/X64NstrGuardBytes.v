(** The linked ca_f_intern_nstr entry, chunk 0222 at byte 1227.
    Every step uses numericExecute on the current 15-byte fetch window.
    The six-byte unsigned branch has displacement -359924. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64DecodeChecker X64DecodeCheckerPrefix
  X64SizedImage X64NumericDecode X64NumericExecution X64NumericPrefix
  X64RomStringCallBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64DecodeChecker X64DecodeCheckerPrefix
  X64SizedImage X64NumericDecode X64NumericExecution X64NumericPrefix
  X64RomStringCallBytes AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrGuardBytes.

Definition Row p xs i width target op :=
  let piece := firstn width (skipn i xs) in
  List.length piece = width /\ (width <= 15)%nat /\
    decodeAt (fun _ => target) (targetName op) (offset p i) piece = Some (op,width).

Lemma tick_row {p xs i width target op} d t :
  Row p xs i width target op -> BytesAt (dmem d) p xs ->
  All (eq t) (interp (fun _ => target) (offset p (i+width)) op d
    (fun u => Done (State u (offset p (i+width)))) (fun q u => Done (State u q))) ->
  Tick (State d (offset p i)) t.
Proof.
  intros [Size [Width Dec]] Image Next.
  pose proof (subpiece_loaded _ _ _ i width Image) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width))
    as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  unfold Tick, numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target), offset_add.
  exact Next.
Qed.

Definition guardBytes : list byte := map B [
  72;137;224; 73;43;71;8; 72;61;152;1;0;0;
  15;130;12;130;250;255; 72;129;236;128;0;0;0].

Lemma nstr_offset b i : offset (nstrPC b) i = W (b + 2123443 + Z.of_nat i).
Proof. unfold nstrPC, offset. now rewrite U_W, W_add_mod. Qed.

Lemma nstr_relative b i width z :
  add (offset (offset (nstrPC b) i) width) (W z) =
    W (b + 2123443 + Z.of_nat (i+width) + z).
Proof.
  rewrite offset_add, nstr_offset. unfold add.
  rewrite !U_W, W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z). reflexivity.
Qed.

Ltac row_shape := split; [reflexivity|]; split; [lia|].
Ltac literal := row_shape; reflexivity.
Lemma op_0 b : Row (nstrPC b) guardBytes 0 3 (W 0)
  (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. literal. Qed.
Lemma op_3 b : Row (nstrPC b) guardBytes 3 4 (W 0)
  (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. literal. Qed.
Lemma op_7 b : Row (nstrPC b) guardBytes 7 6 (W 0)
  (Cmp (Reg RAX) (Imm 408)).
Proof. literal. Qed.
Lemma op_13 b : Row (nstrPC b) guardBytes 13 6 (W (b + 1763538))
  (JumpIf CB EmptyString).
Proof.
  row_shape.
  change ((if X64Words.eqb (add (offset (offset (nstrPC b) 13) 6) (W (-359924)))
      (W (b + 1763538)) then Some (JumpIf CB EmptyString,6%nat) else None) =
    Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (nstrPC b) 13) 6) (W (-359924)) =
    W (b + 1763538)).
  { rewrite nstr_relative. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_19 b : Row (nstrPC b) guardBytes 19 7 (W 0)
  (Bin Sub (Reg RSP) (Imm 128)).
Proof. literal. Qed.
End X64NstrGuardBytes.
Print Assumptions X64NstrGuardBytes.tick_row.
Print Assumptions X64NstrGuardBytes.op_13.
