(** Common instruction rows for the returned-handle guards in
    intern_reserved_pins. Each row is decoded from the corresponding
    slice. Every step fetches from its own current machine memory. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64CheckAPinBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink X64RomMappedChunk
  X64InternalImage AguaLCheckerImage X64CheckerGroup022 X64RomPairBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64CheckAPinBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk
  X64InternalImage AguaLCheckerImage X64RomPairBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedRows.

Definition Slice p xs m := BytesAt m p (map B xs).
Definition LinkedSlice b p xs :=
  forall m, 0 <= b -> 2633170 + b < wordModulus ->
    LoadedImage (checkerImage b) m -> Slice p xs m.

Local Opaque checkerText.
Lemma linked_slice b p xs off len :
  p = W (b + (2124477 + Z.of_nat off)) ->
  firstn len (skipn off (blockBytes X64CheckerBytes0223.linkedBlock)) = map B xs ->
  LinkedSlice b p xs.
Proof.
  intros Addr Piece m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ off len (pair_chunk b m Text)) as Part.
  assert (Start : offset (W (2124477+b)) off = p).
  { rewrite Addr. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, Piece in Part. exact Part.
Qed.

Definition rowPiece xs i width := firstn width (skipn i (map B xs)).
Definition ReservedRow p xs i width target op :=
  List.length (rowPiece xs i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (offset p i)
    (rowPiece xs i width) = Some (op,width).

Lemma reserved_step {p xs i width target op n Q} d :
  ReservedRow p xs i width target op -> Slice p xs (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (offset p (i+width)) op d
      (fun t => Done (State t (offset p (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (offset p i)).
Proof.
  intros [Size [Width Dec]] Image Next.
  assert (Bytes : BytesAt (dmem d) (offset p i) (rowPiece xs i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (offset p i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target), offset_add. exact Next.
Qed.

Lemma reserved_relative z i width disp :
  add (offset (offset (W z) i) width) (W disp) =
    W (z + Z.of_nat i + Z.of_nat width + disp).
Proof.
  rewrite offset_add. unfold add, offset.
  rewrite (U_W (U (W z) + Z.of_nat (i+width))), (U_W disp), W_add_mod.
  rewrite (Z.add_comm _ (disp mod wordModulus)), W_add_mod, (Z.add_comm disp).
  rewrite U_W, <- (Z.add_assoc (z mod wordModulus) (Z.of_nat (i+width)) disp),
    W_add_mod. f_equal. lia.
Qed.

Record GuardRows b p xs j : Prop := {
  guard_store : ReservedRow p xs 0 5 (W 0) (putLocal j RAX);
  guard_limit : ReservedRow p xs 5 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296));
  guard_cmp : ReservedRow p xs 15 5 (W 0) (cmpLocal j);
  guard_jbe : ReservedRow p xs 20 6 (pinErrorPC b) (JumpIf CBE EmptyString)
}.

Definition fuelAt (reload : bool) := if reload then 31%nat else 26%nat.
Definition burnedSteps (reload : bool) := if reload then 7%nat else 6%nat.
Definition nextPC p reload := offset p (fuelAt reload + 4 + 6 + 5).
Record CallRows b p xs j reload dest : Prop := {
  call_guard : GuardRows b p xs j;
  call_arg : reload = true -> ReservedRow p xs 26 5 (W 0) (getLocal RDI j);
  call_sub : ReservedRow p xs (fuelAt reload) 4 (W 0) (Bin Sub (Reg R14) (Imm 1));
  call_jb : ReservedRow p xs (fuelAt reload + 4) 6 (exhaustedPC b) (JumpIf CB EmptyString);
  call_call : ReservedRow p xs (fuelAt reload + 4 + 6) 5 dest (Call EmptyString)
}.

End X64ReservedRows.
