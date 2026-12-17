(** Pinned checker.s lines 111695-111701, PIE VA [0x206e0f,0x206e34),
    file offset 0x205e0f. SHA256 of the 37-byte slice
    5521ca56761d5b2df6ca62a931bbeb660e8cc5e20bddb0990ce0beef472a9d75.
    Locate the slice in linked block 223. At each actual fetch use
    the current memory, including the stack changes since return. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternEntryBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink X64RomMappedChunk
  X64InternalImage AguaLCheckerImage.
From ConLeche Require Import X64CheckerGroup000 X64CheckerSegment000.
From ConLeche Require Import X64CheckerGroup001 X64CheckerSegment001.
From ConLeche Require Import X64CheckerGroup002 X64CheckerSegment002.
From ConLeche Require Import X64CheckerGroup003 X64CheckerSegment003.
From ConLeche Require Import X64CheckerGroup004 X64CheckerSegment004.
From ConLeche Require Import X64CheckerGroup005 X64CheckerSegment005.
From ConLeche Require Import X64CheckerGroup006 X64CheckerSegment006.
From ConLeche Require Import X64CheckerGroup007 X64CheckerSegment007.
From ConLeche Require Import X64CheckerGroup008 X64CheckerSegment008.
From ConLeche Require Import X64CheckerGroup009 X64CheckerSegment009.
From ConLeche Require Import X64CheckerGroup010 X64CheckerSegment010.
From ConLeche Require Import X64CheckerGroup011 X64CheckerSegment011.
From ConLeche Require Import X64CheckerGroup012 X64CheckerSegment012.
From ConLeche Require Import X64CheckerGroup013 X64CheckerSegment013.
From ConLeche Require Import X64CheckerGroup014 X64CheckerSegment014.
From ConLeche Require Import X64CheckerGroup015 X64CheckerSegment015.
From ConLeche Require Import X64CheckerGroup016 X64CheckerSegment016.
From ConLeche Require Import X64CheckerGroup017 X64CheckerSegment017.
From ConLeche Require Import X64CheckerGroup018 X64CheckerSegment018.
From ConLeche Require Import X64CheckerGroup019 X64CheckerSegment019.
From ConLeche Require Import X64CheckerGroup020 X64CheckerSegment020.
From ConLeche Require Import X64CheckerGroup021 X64CheckerSegment021.
From ConLeche Require Import X64CheckerGroup022 X64CheckerSegment022.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternEntryBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk
  X64InternalImage AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomPairBytes.

Definition pairOctets : list Z :=
  [72;137;4;36; 72;139;60;36; 73;199;192;16;0;0;0; 73;199;193;55;0;0;0;
   73;131;238;1; 15;130;163;122;250;255; 232;0;195;4;0].
Definition pairPC b i := offset (afterRomNamesCall b) i.
Definition afterPair b := pairPC b 37.
Definition PairImage b m := BytesAt m (afterRomNamesCall b) (map B pairOctets).

Lemma pair_address b i : pairPC b i = W (b + 2125327 + Z.of_nat i).
Proof.
  unfold pairPC, afterRomNamesCall. rewrite intern_entry_address.
  unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma after_pair_address b : afterPair b = W (b + 2125364).
Proof. unfold afterPair. rewrite pair_address. f_equal. lia. Qed.

Local Opaque imageBytes blockBytes.
Theorem pair_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2124477+b)) (blockBytes X64CheckerBytes0223.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))))))))))))))))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks022 in Present. cbn [app] in Present.
  pose proof (advance_one one0220 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0221 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0222 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Local Transparent blockBytes.
Lemma pair_piece :
  firstn 37 (skipn 850 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B pairOctets.
Proof.
  change (firstn 37 (skipn 850 (List.concat X64CheckerBytes0223.rows)) = map B pairOctets).
  vm_compute. reflexivity.
Qed.

Local Opaque checkerText.
Theorem pair_image b m :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) m -> PairImage b m.
Proof.
  intros Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 850 37 (pair_chunk b m Text)) as Piece.
  assert (Start : offset (W (2124477+b)) 850 = afterRomNamesCall b).
  { unfold afterRomNamesCall. rewrite intern_entry_address.
    unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, pair_piece in Piece. exact Piece.
Qed.

Definition piece i width := firstn width (skipn i (map B pairOctets)).
Definition PairRow b i width target op :=
  List.length (piece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (pairPC b i)
    (piece i width) = Some (op,width).

Lemma pair_step {b i width target op n Q} d :
  PairRow b i width target op -> PairImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (pairPC b (i+width)) op d
      (fun t => Done (State t (pairPC b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (pairPC b i)).
Proof.
  intros [Size [Width Dec]] Image Next.
  assert (Bytes : BytesAt (dmem d) (pairPC b i) (piece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (pairPC b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (pairPC b i) width = pairPC b (i+width)).
  { unfold pairPC. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Lemma pair_rel b i width z :
  add (offset (pairPC b i) width) (W z) =
    W (b + 2125327 + Z.of_nat i + Z.of_nat width + z).
Proof.
  unfold add, offset.
  rewrite (U_W (U (pairPC b i) + Z.of_nat width)), (U_W z), W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z).
  rewrite pair_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2125327 + Z.of_nat i) mod wordModulus) (Z.of_nat width) z),
    W_add_mod. f_equal. lia.
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma op_0 b : PairRow b 0 4 (W 0) (putLocal 0 RAX).
Proof. shape. reflexivity. Qed.
Lemma op_4 b : PairRow b 4 4 (W 0) (getLocal RDI 0).
Proof. shape. reflexivity. Qed.
Lemma op_8 b : PairRow b 8 7 (W 0) (Mov64 (Reg R8) (Imm 16)).
Proof. shape. reflexivity. Qed.
Lemma op_15 b : PairRow b 15 7 (W 0) (Mov64 (Reg R9) (Imm 55)).
Proof. shape. reflexivity. Qed.
Lemma op_22 b : PairRow b 22 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma op_26 b : PairRow b 26 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (pairPC b 26) 6) (W (-361821))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (pairPC b 26) 6) (W (-361821)) = exhaustedPC b).
  { rewrite pair_rel. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_32 b : PairRow b 32 5 (romNamesPC b) (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (pairPC b 32) 5) (W 312064)) (romNamesPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (pairPC b 32) 5) (W 312064) = romNamesPC b).
  { rewrite pair_rel. unfold romNamesPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64RomPairBytes.
Print Assumptions X64RomPairBytes.pair_image X64RomPairBytes.pair_step
  X64RomPairBytes.op_26 X64RomPairBytes.op_32 X64RomPairBytes.after_pair_address.
