(** Direct indexed ByteArray.utf8DecodeChar? and validateUTF8At definitions
    from the pinned Lean libraries, connected to their proved list view. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanCursor ScanFastHexSlice ScanUtf8ByteClass ScanUtf8Checked ScanUtf8List.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8Cursor.
Definition charAt b i : option nat :=
  if i<?List.length b then
    match ScanUtf8ByteClass.first(ScanCursor.byteAt b i)with
    | ScanUtf8ByteClass.Invalid=>None
    | ScanUtf8ByteClass.Done=>Some(ScanCursor.byteAt b i)
    | ScanUtf8ByteClass.OneMore=>if i+1<?List.length b then
        option_map Z.to_nat(ScanUtf8Checked.assemble2(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1)))else None
    | ScanUtf8ByteClass.TwoMore=>if i+2<?List.length b then
        option_map Z.to_nat(ScanUtf8Checked.assemble3(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1))(ScanCursor.byteAt b(i+2)))else None
    | ScanUtf8ByteClass.ThreeMore=>if i+3<?List.length b then
        option_map Z.to_nat(ScanUtf8Checked.assemble4(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1))(ScanCursor.byteAt b(i+2))(ScanCursor.byteAt b(i+3)))else None
    end else None.
Definition validateAt b i : bool :=
  if i<?List.length b then
    match ScanUtf8ByteClass.first(ScanCursor.byteAt b i)with
    | ScanUtf8ByteClass.Invalid=>false
    | ScanUtf8ByteClass.Done=>true
    | ScanUtf8ByteClass.OneMore=>if i+1<?List.length b then
        ScanUtf8Checked.verify2(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1))else false
    | ScanUtf8ByteClass.TwoMore=>if i+2<?List.length b then
        ScanUtf8Checked.verify3(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1))(ScanCursor.byteAt b(i+2))else false
    | ScanUtf8ByteClass.ThreeMore=>if i+3<?List.length b then
        ScanUtf8Checked.verify4(ScanCursor.byteAt b i)(ScanCursor.byteAt b(i+1))(ScanCursor.byteAt b(i+2))(ScanCursor.byteAt b(i+3))else false
    end else false.
Theorem validateAt_isSome b i : validateAt b i=ScanUtf8Checked.isSome(charAt b i).
Proof.
  unfold validateAt,charAt;destruct(i<?List.length b);[|reflexivity].
  destruct(ScanUtf8ByteClass.first(ScanCursor.byteAt b i));try reflexivity.
  - destruct(i+1<?List.length b);[|reflexivity];rewrite ScanUtf8Checked.verify2_isSome.
    destruct(ScanUtf8Checked.assemble2 _ _);reflexivity.
  - destruct(i+2<?List.length b);[|reflexivity];rewrite ScanUtf8Checked.verify3_isSome.
    destruct(ScanUtf8Checked.assemble3 _ _ _);reflexivity.
  - destruct(i+3<?List.length b);[|reflexivity];rewrite ScanUtf8Checked.verify4_isSome.
    destruct(ScanUtf8Checked.assemble4 _ _ _ _);reflexivity.
Qed.
Lemma byteAt_suffix b i k : ScanCursor.byteAt b(i+k)=nth k(skipn i b)0.
Proof. apply ScanFastHexSlice.byteAt_suffix. Qed.
Lemma erased_pair (r:option nat) (n:nat) :
  option_map(@fst nat nat)(option_map(fun cp=>(cp,n))r)=r.
Proof. destruct r;reflexivity. Qed.
Theorem charAt_list b i : charAt b i=option_map(@fst nat nat)(ScanUtf8List.step(skipn i b)).
Proof.
  unfold charAt;destruct(i<?List.length b)eqn:Inside.
  2:{apply Nat.ltb_ge in Inside;rewrite ScanCursor.suffix_end by exact Inside;reflexivity. }
  apply Nat.ltb_lt in Inside.
  pose proof(ScanCursor.suffix_cons b i Inside)as Suffix.
  remember(ScanCursor.byteAt b i)as a eqn:Head.
  rewrite Suffix;cbn [ScanUtf8List.step].
  destruct(ScanUtf8ByteClass.first a);try reflexivity.
  all: rewrite !(byteAt_suffix b i),Suffix;cbn [nth].
  - destruct(skipn(S i)b)as[|x rest]eqn:Tail;cbn [List.length]in *.
    + assert(E:(i+1<?List.length b)=false)by
        (apply Nat.ltb_ge;pose proof(f_equal(@List.length nat)Tail);rewrite length_skipn in H;cbn in H;lia).
      rewrite E;reflexivity.
    + assert(E:(i+1<?List.length b)=true)by
        (apply Nat.ltb_lt;pose proof(f_equal(@List.length nat)Tail);rewrite length_skipn in H;cbn in H;lia).
      rewrite E;cbn [nth];symmetry;apply erased_pair.
  - destruct(skipn(S i)b)as[|x [|y rest]]eqn:Tail;
      pose proof(f_equal(@List.length nat)Tail)as Len;rewrite length_skipn in Len;cbn [List.length]in Len.
    + assert(E:(i+2<?List.length b)=false)by(apply Nat.ltb_ge;lia);rewrite E;reflexivity.
    + assert(E:(i+2<?List.length b)=false)by(apply Nat.ltb_ge;lia);rewrite E;reflexivity.
    + assert(E:(i+2<?List.length b)=true)by(apply Nat.ltb_lt;lia);rewrite E;cbn [nth];symmetry;apply erased_pair.
  - destruct(skipn(S i)b)as[|x [|y [|z rest]]]eqn:Tail;
      pose proof(f_equal(@List.length nat)Tail)as Len;rewrite length_skipn in Len;cbn [List.length]in Len.
    + assert(E:(i+3<?List.length b)=false)by(apply Nat.ltb_ge;lia);rewrite E;reflexivity.
    + assert(E:(i+3<?List.length b)=false)by(apply Nat.ltb_ge;lia);rewrite E;reflexivity.
    + assert(E:(i+3<?List.length b)=false)by(apply Nat.ltb_ge;lia);rewrite E;reflexivity.
    + assert(E:(i+3<?List.length b)=true)by(apply Nat.ltb_lt;lia);rewrite E;cbn [nth];symmetry;apply erased_pair.
Qed.
End ScanUtf8Cursor.
Print Assumptions ScanUtf8Cursor.charAt_list.
Print Assumptions ScanUtf8Cursor.validateAt_isSome.
