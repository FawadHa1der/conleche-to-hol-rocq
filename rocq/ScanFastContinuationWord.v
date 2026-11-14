(** Modular surrogate lookahead: earlier byte/hex failures prevent later
    wrapped lookahead from affecting the result, including near 2^64. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanFastHexWord ScanFastHexSlice
  ScanFastHexIndexWord ScanFastSurrogateWord ScanFastEscapeOne ScanFastEscapeBounds.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastContinuationWord.
Definition continuation width (b:Bytes) j (v:Z) : Z*nat :=
  let j1:=(j+1)mod width in let j2:=(j1+1)mod width in let j3:=(j2+1)mod width in
  let cont:=(ScanCursor.byteAt b j=?92)&&(ScanCursor.byteAt b j1=?117)&&
    ((ScanCursor.byteAt b j2=?100)||(ScanCursor.byteAt b j2=?68)) in
  match (if cont then ScanFastHexIndexWord.hex3 width b j3 else None) with
  | Some w => if (w<?3072)%Z then (65533%Z,j) else
      let j4:=(j3+1)mod width in let j5:=(j4+1)mod width in let j6:=(j5+1)mod width in
      (ScanFastSurrogateWord.code v w,j6)
  | None => (65533%Z,j)
  end.
Lemma hex3_read_bound b j v : ScanFastHexWord.hex3 b j=Some v -> j+3<=length b.
Proof.
  rewrite ScanFastHexSlice.hex3_suffix.
  destruct(skipn j b)as[|a[|c[|d rest]]]eqn:E;try discriminate.
  pose proof(f_equal(@length nat)E)as size;rewrite length_skipn in size;cbn[length]in size;intro H;lia.
Qed.
Theorem refines width b j v : length b<width ->
  continuation width b j v=ScanFastEscapeOne.continuation b j v.
Proof.
  intro size;unfold continuation,ScanFastEscapeOne.continuation.
  destruct(ScanCursor.byteAt b j=?92)eqn:C0;[|reflexivity].
  apply Nat.eqb_eq in C0.
  assert(J:j<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite C0;discriminate).
  rewrite(Nat.mod_small(j+1)width)by lia.
  destruct(ScanCursor.byteAt b(j+1)=?117)eqn:C1;[|reflexivity].
  apply Nat.eqb_eq in C1.
  assert(J1:j+1<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite C1;discriminate).
  rewrite(Nat.mod_small(j+1+1)width)by lia.
  destruct((ScanCursor.byteAt b(j+1+1)=?100)||(ScanCursor.byteAt b(j+1+1)=?68))eqn:C2;[|reflexivity].
  assert(J2:j+1+1<length b).
  { apply ScanFastEscapeBounds.byte_nonzero;intro zero;rewrite zero in C2;discriminate. }
  rewrite(Nat.mod_small(j+1+1+1)width)by lia.
  cbn[andb]. rewrite ScanFastHexIndexWord.hex3_refines by exact size.
  destruct(ScanFastHexWord.hex3 b(j+1+1+1))as[w|]eqn:H;[|reflexivity].
  destruct(w<?3072)%Z;[reflexivity|].
  pose proof(hex3_read_bound b(j+1+1+1)w H)as room.
  rewrite(Nat.mod_small(j+1+1+1+1)width)by lia.
  rewrite(Nat.mod_small(j+1+1+1+1+1)width)by lia.
  rewrite(Nat.mod_small(j+1+1+1+1+1+1)width)by lia;reflexivity.
Qed.
End ScanFastContinuationWord.
Print Assumptions ScanFastContinuationWord.refines.
