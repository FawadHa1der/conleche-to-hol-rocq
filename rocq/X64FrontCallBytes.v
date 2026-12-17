(** Three occurrences of the same check_a spill and nullary call.
    The immediate continuation after intern_reserved_pins and the one
    after builtin_prelude are adjacent in the pinned ELF. The same rows
    recur later at the call to intern_all_pins after preparation. *)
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
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64InternCallBytes X64RomBlockOps
  X64CodeOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk X64InternalImage
  X64ReservedRows AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64FrontCallBytes.

Definition afterBuiltin b := offset (afterInternCall b) 20.
Definition afterFront b := offset (afterBuiltin b) 20.
Definition afterPrepare b := W (b + 1844728).
Definition afterAllPins b := offset (afterPrepare b) 20.
Definition builtinPC b := W (b + 1816399).
Definition frontPC b := W (b + 1997010).
Definition allPinsPC b := W (b + 2116385).

Lemma after_intern_address b : afterInternCall b = W (b + 1844646).
Proof. unfold afterInternCall. rewrite intern_address. f_equal. lia. Qed.
Lemma after_builtin_address b : afterBuiltin b = W (b + 1844666).
Proof.
  unfold afterBuiltin. rewrite after_intern_address.
  unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma after_front_address b : afterFront b = W (b + 1844686).
Proof.
  unfold afterFront. rewrite after_builtin_address.
  unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma after_prepare_address b : afterPrepare b = W (b + 1844728).
Proof. reflexivity. Qed.
Lemma after_all_pins_address b : afterAllPins b = W (b + 1844748).
Proof.
  unfold afterAllPins, afterPrepare, offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Local Opaque imageBytes blockBytes.
Theorem check_a_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1842600+b)) (blockBytes X64CheckerBytes0099.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group008 (advance group007 (advance group006
    (advance group005 (advance group004 (advance group003
    (advance group002 (advance group001 (advance group000 Present))))))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks009 in Present. cbn [app] in Present.
  pose proof (advance_one one0090 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0091 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0092 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0093 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0094 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0095 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0096 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0097 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0098 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Local Transparent blockBytes.
Local Opaque checkerText.
Lemma check_a_slice b p xs off :
  p = W (b + (1842600 + Z.of_nat off)) ->
  firstn 20 (skipn off (blockBytes X64CheckerBytes0099.linkedBlock)) = map B xs ->
  LinkedSlice b p xs.
Proof.
  intros Addr Piece m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ off 20 (check_a_chunk b m Text)) as Part.
  assert (Start : offset (W (1842600+b)) off = p).
  { rewrite Addr. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, Piece in Part. exact Part.
Qed.

Record NullaryRows b p xs dest : Prop := {
  nr_save : ReservedRow p xs 0 5 (W 0) (putLocal 2 RAX);
  nr_sub : ReservedRow p xs 5 4 (W 0) (Bin Sub (Reg R14) (Imm 1));
  nr_jb : ReservedRow p xs 9 6 (exhaustedPC b) (JumpIf CB EmptyString);
  nr_call : ReservedRow p xs 15 5 dest (Call EmptyString)
}.

Local Ltac shape := split; [reflexivity|split; [lia|]].

Definition builtinOctets : list Z :=
  [72;137;68;36;16; 73;131;238;1; 15;130;29;195;254;255; 232;149;145;255;255].

Lemma builtin_piece :
  firstn 20 (skipn 2046 (blockBytes X64CheckerBytes0099.linkedBlock)) = map B builtinOctets.
Proof.
  change (firstn 20 (skipn 2046 (List.concat X64CheckerBytes0099.rows)) = map B builtinOctets).
  vm_compute. reflexivity.
Qed.
Lemma builtin_slice b : LinkedSlice b (afterInternCall b) builtinOctets.
Proof.
  refine (check_a_slice b _ _ 2046 _ builtin_piece). exact (after_intern_address b).
Qed.

Theorem builtin_rows b :
  NullaryRows b (afterInternCall b) builtinOctets (builtinPC b).
Proof.
  constructor.
  - shape. reflexivity.
  - shape. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterInternCall b) 9) 6) (W (-81123))) (exhaustedPC b)
      then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
    assert (Hit : add (offset (offset (afterInternCall b) 9) 6) (W (-81123)) = exhaustedPC b).
    { rewrite after_intern_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterInternCall b) 15) 5) (W (-28267))) (builtinPC b)
      then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
    assert (Hit : add (offset (offset (afterInternCall b) 15) 5) (W (-28267)) = builtinPC b).
    { rewrite after_intern_address, reserved_relative. unfold builtinPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Definition frontOctets : list Z :=
  [72;137;68;36;16; 73;131;238;1; 15;130;9;195;254;255; 232;4;83;2;0].

Lemma front_piece :
  firstn 20 (skipn 2066 (blockBytes X64CheckerBytes0099.linkedBlock)) = map B frontOctets.
Proof.
  change (firstn 20 (skipn 2066 (List.concat X64CheckerBytes0099.rows)) = map B frontOctets).
  vm_compute. reflexivity.
Qed.
Lemma front_slice b : LinkedSlice b (afterBuiltin b) frontOctets.
Proof.
  refine (check_a_slice b _ _ 2066 _ front_piece). exact (after_builtin_address b).
Qed.

Theorem front_rows b :
  NullaryRows b (afterBuiltin b) frontOctets (frontPC b).
Proof.
  constructor.
  - shape. reflexivity.
  - shape. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterBuiltin b) 9) 6) (W (-81143))) (exhaustedPC b)
      then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
    assert (Hit : add (offset (offset (afterBuiltin b) 9) 6) (W (-81143)) = exhaustedPC b).
    { rewrite after_builtin_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterBuiltin b) 15) 5) (W (152324))) (frontPC b)
      then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
    assert (Hit : add (offset (offset (afterBuiltin b) 15) 5) (W (152324)) = frontPC b).
    { rewrite after_builtin_address, reserved_relative. unfold frontPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Definition allPinsOctets : list Z :=
  [72;137;68;36;16; 73;131;238;1; 15;130;203;194;254;255; 232;21;37;4;0].

Lemma allPins_piece :
  firstn 20 (skipn 2128 (blockBytes X64CheckerBytes0099.linkedBlock)) = map B allPinsOctets.
Proof.
  change (firstn 20 (skipn 2128 (List.concat X64CheckerBytes0099.rows)) = map B allPinsOctets).
  vm_compute. reflexivity.
Qed.
Lemma allPins_slice b : LinkedSlice b (afterPrepare b) allPinsOctets.
Proof.
  refine (check_a_slice b _ _ 2128 _ allPins_piece). exact (after_prepare_address b).
Qed.

Theorem allPins_rows b :
  NullaryRows b (afterPrepare b) allPinsOctets (allPinsPC b).
Proof.
  constructor.
  - shape. reflexivity.
  - shape. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterPrepare b) 9) 6) (W (-81205))) (exhaustedPC b)
      then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
    assert (Hit : add (offset (offset (afterPrepare b) 9) 6) (W (-81205)) = exhaustedPC b).
    { rewrite after_prepare_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
  - shape.
    change ((if X64Words.eqb (add (offset (offset (afterPrepare b) 15) 5) (W (271637))) (allPinsPC b)
      then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
    assert (Hit : add (offset (offset (afterPrepare b) 15) 5) (W (271637)) = allPinsPC b).
    { rewrite after_prepare_address, reserved_relative. unfold allPinsPC. f_equal. lia. }
    rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64FrontCallBytes.
