(** check_a immediately after the return from front_run. The branch
    and the shared return block lie in adjacent linked blocks. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternCallBytes
  X64RomBlockOps X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink
  X64RomMappedChunk X64InternalImage X64ReservedRows AguaLCheckerImage.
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
From ConLeche Require Import X64FrontCallBytes X64CheckerGroup010 X64CheckerSegment010.
Import ListNotations X64FrontCallBytes X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64InternCallBytes X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk X64InternalImage
  X64ReservedRows AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64FrontDecisionBytes.

Definition decisionPC b i := offset (afterFront b) i.
Definition returnPC b := W (b + 1844879).
Definition preparePC b := W (b + 2381729).

Lemma decision_address b i : decisionPC b i = W (b + 1844686 + Z.of_nat i).
Proof.
  unfold decisionPC. rewrite after_front_address.
  unfold offset. rewrite U_W, W_add_mod. reflexivity.
Qed.
Lemma prepare_return b : offset (afterFront b) 42 = afterPrepare b.
Proof.
  change (decisionPC b 42 = afterPrepare b).
  rewrite decision_address, after_prepare_address. f_equal. lia.
Qed.

Definition decisionOctets : list Z :=
  [72;137;68;36;8; 72;131;124;36;8;0; 116;14; 72;199;192;1;0;0;0;
   233;168;0;0;0; 235;0; 73;131;238;1; 15;130;223;194;254;255; 232;169;49;8;0].
Definition returnOctets : list Z := [72;131;196;56;195].

Local Opaque imageBytes blockBytes.
Theorem check_return_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1844761+b)) (blockBytes X64CheckerBytes0100.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group009 (advance group008 (advance group007 (advance group006
    (advance group005 (advance group004 (advance group003
    (advance group002 (advance group001 (advance group000 Present)))))))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks010 in Present. cbn [app] in Present.
  exact (first _ _ _ _ _ Present).
Qed.
Local Transparent blockBytes.
Local Opaque checkerText.

Lemma decision_piece :
  firstn 42 (skipn 2086 (blockBytes X64CheckerBytes0099.linkedBlock)) = map B decisionOctets.
Proof.
  change (firstn 42 (skipn 2086 (List.concat X64CheckerBytes0099.rows)) = map B decisionOctets).
  vm_compute. reflexivity.
Qed.
Lemma return_piece :
  firstn 5 (skipn 118 (blockBytes X64CheckerBytes0100.linkedBlock)) = map B returnOctets.
Proof.
  change (firstn 5 (skipn 118 (List.concat X64CheckerBytes0100.rows)) = map B returnOctets).
  vm_compute. reflexivity.
Qed.

Lemma decision_slice b : LinkedSlice b (afterFront b) decisionOctets.
Proof.
  intros m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 2086 42 (check_a_chunk b m Text)) as Part.
  assert (Start : offset (W (1842600+b)) 2086 = afterFront b).
  { rewrite after_front_address. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, decision_piece in Part. exact Part.
Qed.

Lemma return_slice b : LinkedSlice b (returnPC b) returnOctets.
Proof.
  intros m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 118 5 (check_return_chunk b m Text)) as Part.
  assert (Start : offset (W (1844761+b)) 118 = returnPC b).
  { unfold returnPC, offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, return_piece in Part. exact Part.
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].

Lemma decision_op_0 b : ReservedRow (afterFront b) decisionOctets 0 5 (W 0)
    (putLocal 1 RAX).
Proof. shape. reflexivity. Qed.

Lemma decision_op_5 b : ReservedRow (afterFront b) decisionOctets 5 6 (W 0)
    (Cmp (Mem (localAddr 1)) (Imm 0)).
Proof. shape. reflexivity. Qed.

Lemma decision_op_11 b : ReservedRow (afterFront b) decisionOctets 11 2 (decisionPC b 27)
    (JumpIf CE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFront b) 11) 2) (W (14))) (decisionPC b 27)
    then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
  assert (Hit : add (offset (offset (afterFront b) 11) 2) (W (14)) = decisionPC b 27).
  { rewrite after_front_address, reserved_relative. rewrite decision_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decision_op_13 b : ReservedRow (afterFront b) decisionOctets 13 7 (W 0)
    (Mov64 (Reg RAX) (Imm 1)).
Proof. shape. reflexivity. Qed.

Lemma decision_op_20 b : ReservedRow (afterFront b) decisionOctets 20 5 (returnPC b)
    (Jump EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFront b) 20) 5) (W (168))) (returnPC b)
    then Some (Jump EmptyString,5%nat) else None) = Some (Jump EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterFront b) 20) 5) (W (168)) = returnPC b).
  { rewrite after_front_address, reserved_relative. unfold returnPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decision_op_25 b : ReservedRow (afterFront b) decisionOctets 25 2 (decisionPC b 27)
    (Jump EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFront b) 25) 2) (W (0))) (decisionPC b 27)
    then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
  assert (Hit : add (offset (offset (afterFront b) 25) 2) (W (0)) = decisionPC b 27).
  { rewrite after_front_address, reserved_relative. rewrite decision_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decision_op_27 b : ReservedRow (afterFront b) decisionOctets 27 4 (W 0)
    (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.

Lemma decision_op_31 b : ReservedRow (afterFront b) decisionOctets 31 6 (exhaustedPC b)
    (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFront b) 31) 6) (W (-81185))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterFront b) 31) 6) (W (-81185)) = exhaustedPC b).
  { rewrite after_front_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decision_op_37 b : ReservedRow (afterFront b) decisionOctets 37 5 (preparePC b)
    (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFront b) 37) 5) (W (537001))) (preparePC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterFront b) 37) 5) (W (537001)) = preparePC b).
  { rewrite after_front_address, reserved_relative. unfold preparePC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma return_op_0 b : ReservedRow (returnPC b) returnOctets 0 4 (W 0)
    (Bin Add (Reg RSP) (Imm 56)).
Proof. shape. reflexivity. Qed.

Lemma return_op_4 b : ReservedRow (returnPC b) returnOctets 4 1 (W 0) Ret.
Proof. shape. reflexivity. Qed.

End X64FrontDecisionBytes.
