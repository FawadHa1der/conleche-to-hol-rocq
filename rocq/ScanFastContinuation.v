(** Exact codepoint and remaining bytes after the indexed Dxxx lookahead. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanEscapeStep ScanFastHexWord
  ScanFastHexSlice ScanFastEscapeOne ScanSurrogateLookahead.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastContinuation.

Definition readout (b:Bytes) (r:Z*nat) : nat*Bytes :=
  (Z.to_nat (fst r),skipn (snd r) b).

Lemma suffix_offset (b:Bytes) j k : skipn (j+k) b = skipn k (skipn j b).
Proof. rewrite skipn_skipn; f_equal; lia. Qed.

Theorem lookahead b j v :
  readout b (ScanFastEscapeOne.continuation b j (Z.of_nat v)) =
    ScanSurrogateLookahead.look v (skipn j b).
Proof.
  unfold ScanFastEscapeOne.continuation,ScanSurrogateLookahead.look.
  replace (j+1+1+1) with (j+3) by lia.
  replace (j+1+1) with (j+2) by lia.
  replace j with (j+0) at 1 by lia.
  rewrite !(ScanFastHexSlice.byteAt_suffix b j).
  rewrite ScanFastHexSlice.hex3_suffix,suffix_offset.
  destruct ((nth 0 (skipn j b) 0 =?92) && (nth 1 (skipn j b) 0 =?117) &&
      ((nth 2 (skipn j b) 0 =?100) || (nth 2 (skipn j b) 0 =?68))); [|reflexivity].
  destruct (skipn 3 (skipn j b)) as [|a [|c [|d rest]]]; try reflexivity.
  destruct (ScanFastHexSlice.listHex3 a c d) as [w|]; [|reflexivity].
  cbn [option_map].
  change (Z.of_nat w <? 3072)%Z with (Z.of_nat w <? Z.of_nat 3072)%Z.
  rewrite <- ScanFastEscapeOne.nat_lt_z.
  destruct (w <? 3072); [reflexivity|].
  unfold readout; cbn [fst snd]. rewrite ScanFastEscapeOne.surrogate_code_nat,Nat2Z.id.
  replace (j+3+1+1+1) with (j+6) by lia.
  rewrite suffix_offset; reflexivity.
Qed.

Theorem source b j v :
  readout b (ScanFastEscapeOne.continuation b j (Z.of_nat v)) =
    ScanEscapeStep.surrogate v (skipn j b).
Proof. rewrite lookahead; apply ScanSurrogateLookahead.exact. Qed.

Theorem next b j v :
  snd (ScanFastEscapeOne.continuation b j v)=j \/
  snd (ScanFastEscapeOne.continuation b j v)=j+6.
Proof.
  unfold ScanFastEscapeOne.continuation.
  destruct ((ScanCursor.byteAt b j =?92) && (ScanCursor.byteAt b (j+1) =?117) &&
      ((ScanCursor.byteAt b (j+1+1) =?100) || (ScanCursor.byteAt b (j+1+1) =?68))); [|left;reflexivity].
  destruct (ScanFastHexWord.hex3 b (j+1+1+1)) as [w|]; [|left;reflexivity].
  destruct (w <?3072)%Z; [left;reflexivity|right;cbn [snd];lia].
Qed.

Theorem advanced_bound b j v :
  snd (ScanFastEscapeOne.continuation b j v)<>j -> j+6<=length b.
Proof.
  unfold ScanFastEscapeOne.continuation.
  destruct ((ScanCursor.byteAt b j =?92) && (ScanCursor.byteAt b (j+1) =?117) &&
      ((ScanCursor.byteAt b (j+1+1) =?100) || (ScanCursor.byteAt b (j+1+1) =?68))); [|contradiction].
  rewrite ScanFastHexSlice.hex3_suffix.
  destruct (skipn (j+1+1+1) b) as [|a [|c [|d rest]]] eqn:E; try contradiction.
  pose proof (f_equal (@length nat) E) as size; rewrite length_skipn in size; cbn [length] in size.
  intro H; lia.
Qed.

End ScanFastContinuation.
Print Assumptions ScanFastContinuation.source.
Print Assumptions ScanFastContinuation.advanced_bound.
