(** Modular lookahead is exact even for incomplete escapes: the first
    missing byte is zero, whose hex decoding fails before any wrapped tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanFastHexWord ScanFastEscapeBounds.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastHexIndexWord.
Definition hex3 (width:nat) (b:Bytes) (j:nat) : option Z :=
  let j1:=(j+1)mod width in let j2:=(j1+1)mod width in
  match ScanFastHexWord.hexVal(ScanCursor.byteAt b j),
      ScanFastHexWord.hexVal(ScanCursor.byteAt b j1),
      ScanFastHexWord.hexVal(ScanCursor.byteAt b j2) with
  | Some a,Some c,Some d => Some(ScanFastHexWord.pack3 a c d)
  | _,_,_ => None
  end.
Definition hex4 (width:nat) (b:Bytes) (j:nat) : option Z :=
  let j1:=(j+1)mod width in let j2:=(j1+1)mod width in let j3:=(j2+1)mod width in
  match ScanFastHexWord.hexVal(ScanCursor.byteAt b j),
      ScanFastHexWord.hexVal(ScanCursor.byteAt b j1),
      ScanFastHexWord.hexVal(ScanCursor.byteAt b j2),
      ScanFastHexWord.hexVal(ScanCursor.byteAt b j3) with
  | Some a,Some c,Some d,Some e => Some(ScanFastHexWord.pack4 a c d e)
  | _,_,_,_ => None
  end.
Lemma digit_inside b j v : ScanFastHexWord.hexVal(ScanCursor.byteAt b j)=Some v -> j<length b.
Proof.
  intro H;apply ScanFastEscapeBounds.byte_nonzero;intro zero;rewrite zero in H;discriminate.
Qed.
Theorem hex3_refines width b j : length b<width -> hex3 width b j=ScanFastHexWord.hex3 b j.
Proof.
  intro size;unfold hex3,ScanFastHexWord.hex3.
  destruct(ScanFastHexWord.hexVal(ScanCursor.byteAt b j))as[a|]eqn:A;[|reflexivity].
  pose proof(digit_inside b j a A)as inside.
  rewrite (Nat.mod_small (j+1) width) by lia.
  destruct(ScanFastHexWord.hexVal(ScanCursor.byteAt b(j+1)))as[c|]eqn:C;[|reflexivity].
  pose proof(digit_inside b(j+1)c C)as next.
  rewrite (Nat.mod_small (j+1+1) width) by lia;reflexivity.
Qed.
Theorem hex4_refines width b j : length b<width -> hex4 width b j=ScanFastHexWord.hex4 b j.
Proof.
  intro size;unfold hex4,ScanFastHexWord.hex4.
  destruct(ScanFastHexWord.hexVal(ScanCursor.byteAt b j))as[a|]eqn:A;[|reflexivity].
  pose proof(digit_inside b j a A)as inside.
  rewrite (Nat.mod_small (j+1) width) by lia.
  destruct(ScanFastHexWord.hexVal(ScanCursor.byteAt b(j+1)))as[c|]eqn:C;[|reflexivity].
  pose proof(digit_inside b(j+1)c C)as next.
  rewrite (Nat.mod_small (j+1+1) width) by lia.
  destruct(ScanFastHexWord.hexVal(ScanCursor.byteAt b(j+1+1)))as[d|]eqn:D;[|reflexivity].
  pose proof(digit_inside b(j+1+1)d D)as last.
  rewrite (Nat.mod_small (j+1+1+1) width) by lia;reflexivity.
Qed.
End ScanFastHexIndexWord.
Print Assumptions ScanFastHexIndexWord.hex3_refines.
Print Assumptions ScanFastHexIndexWord.hex4_refines.
