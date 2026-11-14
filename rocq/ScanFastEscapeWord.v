(** Actual USize cursor additions in a single escape; source-order failure
    makes the correspondence hold with only the guarded input-size bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanFastHexWord ScanFastHexIndexWord
  ScanFastEscapeOne ScanFastEscapeBounds ScanFastContinuationWord.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastEscapeWord.
Definition escape width (b:Bytes) j : option(Z*nat) :=
  let j1:=(j+1)mod width in let j2:=(j1+1)mod width in
  let d:=ScanCursor.byteAt b j1 in
  match ScanFastEscapeOne.simple d with
  | Some cp => Some(cp,j2)
  | None => if negb(d=?117)then None else
      match ScanFastHexIndexWord.hex4 width b j2 with
      | None => None
      | Some v =>
        let j3:=(j2+1)mod width in let j4:=(j3+1)mod width in
        let j5:=(j4+1)mod width in let j6:=(j5+1)mod width in
        if((v<?55296)||(57344<=?v))%Z then Some(v,j6)
        else if(56320<=?v)%Z then Some(65533%Z,j6)
        else Some(ScanFastContinuationWord.continuation width b j6 v)
      end
  end.
Theorem refines width b j : length b<width -> j<length b ->
  escape width b j=ScanFastEscapeOne.escape b j.
Proof.
  intros size inside;unfold escape,ScanFastEscapeOne.escape.
  rewrite(Nat.mod_small(j+1)width)by lia.
  destruct(ScanFastEscapeOne.simple(ScanCursor.byteAt b(j+1)))as[cp|]eqn:S.
  - assert(next:j+1<length b).
    { apply ScanFastEscapeBounds.byte_nonzero;intro zero;rewrite zero in S;discriminate. }
    rewrite(Nat.mod_small(j+1+1)width)by lia;reflexivity.
  - destruct(negb(ScanCursor.byteAt b(j+1)=?117))eqn:U;[reflexivity|].
    apply negb_false_iff,Nat.eqb_eq in U.
    assert(next:j+1<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite U;discriminate).
    rewrite(Nat.mod_small(j+1+1)width)by lia.
    rewrite ScanFastHexIndexWord.hex4_refines by exact size.
    destruct(ScanFastHexWord.hex4 b(j+1+1))as[v|]eqn:H;[|reflexivity].
    pose proof(ScanFastEscapeBounds.hex4_read_bound b(j+1+1)v H)as room.
    rewrite(Nat.mod_small(j+1+1+1)width)by lia.
    rewrite(Nat.mod_small(j+1+1+1+1)width)by lia.
    rewrite(Nat.mod_small(j+1+1+1+1+1)width)by lia.
    rewrite(Nat.mod_small(j+1+1+1+1+1+1)width)by lia.
    destruct((v<?55296)||(57344<=?v))%Z;[reflexivity|].
    destruct(56320<=?v)%Z;[reflexivity|].
    rewrite ScanFastContinuationWord.refines by exact size;reflexivity.
Qed.
End ScanFastEscapeWord.
Print Assumptions ScanFastEscapeWord.refines.
