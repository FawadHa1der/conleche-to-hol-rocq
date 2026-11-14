(** Correspondence between the indexed scanner's UInt32 escape decoder and
    the cursor-relative scalar contract of the actual UInt64 implementation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontEscapeScalar AguaLFrontSourceSimpleEscape AguaLFrontIndexedHex
 ScanCursor ScanFastEscapeOne ScanFastHexWord ScanFastSurrogateWord.
Import AguaLFrontEscapeScalar AguaLFrontSourceSimpleEscape AguaLFrontIndexedHex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIndexedEscape.
Definition indexedFetch bytes index offset:=Z.of_nat(ScanCursor.byteAt bytes(index+Z.to_nat offset)).
Lemma indexed_simple_scalar d : ScanFastEscapeOne.simple d=
 if (Z.of_nat d=?34)||((Z.of_nat d=?92)||(Z.of_nat d=?47)) then Some(Z.of_nat d)
 else if Z.of_nat d=?98 then Some 8 else if Z.of_nat d=?102 then Some 12
 else if Z.of_nat d=?110 then Some 10 else if Z.of_nat d=?114 then Some 13
 else if Z.of_nat d=?116 then Some 9 else None.
Proof.
 rewrite ScanFastEscapeOne.simple_refines,simple_escape_decision,!nat_eq_z.
 change(Z.of_nat 34)with 34;change(Z.of_nat 92)with 92;change(Z.of_nat 47)with 47;
 change(Z.of_nat 98)with 98;change(Z.of_nat 102)with 102;change(Z.of_nat 110)with 110;
 change(Z.of_nat 114)with 114;change(Z.of_nat 116)with 116.
 repeat match goal with|-context[if ?c then _ else _]=>destruct c end;reflexivity.
Qed.
Lemma indexed_continuation_scalar bytes index high :
 ScanFastEscapeOne.continuation bytes(index+6)high=
 let result:=escapeSurScalar(indexedFetch bytes index)high in
 (fst result,(index+Z.to_nat(snd result))%nat).
Proof.
 unfold ScanFastEscapeOne.continuation,escapeSurScalar,indexedFetch.
 rewrite indexed_hex3_scalar.
 change(Z.to_nat 6)with 6%nat.
change(Z.to_nat 7)with 7%nat.
change(Z.to_nat 8)with 8%nat.
change(Z.to_nat 9)with 9%nat.
change(Z.to_nat 10)with 10%nat.
change(Z.to_nat 11)with 11%nat.
 rewrite !nat_eq_z.
 change(Z.of_nat 92)with 92;change(Z.of_nat 117)with 117;
 change(Z.of_nat 100)with 100;change(Z.of_nat 68)with 68.
 replace(index+6+1+1+1+1+1+1)%nat with(index+12)%nat by lia.
 replace(index+6+1+1+1)%nat with(index+9)%nat by lia.
 replace(index+6+1+1)%nat with(index+8)%nat by lia.
 replace(index+6+1)%nat with(index+7)%nat by lia.
 replace(index+9+1)%nat with(index+10)%nat by lia.
 replace(index+9+2)%nat with(index+11)%nat by lia.
 rewrite andb_assoc.
 repeat first[reflexivity|progress cbn[fst snd]|rewrite ScanFastSurrogateWord.code_exact|
  match goal with
  | |-context[if ?c then _ else _]=>destruct c
  | |-context[AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar3 ?a ?b ?c]=>destruct(AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar3 a b c)
  end].
Qed.
Theorem indexed_escape_scalar bytes index :
 ScanFastEscapeOne.escape bytes index=
 option_map(fun result=>(fst result,(index+Z.to_nat(snd result))%nat))
   (escapeOneScalar(indexedFetch bytes index)).
Proof.
 unfold ScanFastEscapeOne.escape;rewrite indexed_simple_scalar,indexed_hex4_scalar.
 replace(index+1+1+1+1+1+1)%nat with(index+6)%nat by lia.
 replace(index+1+1+3)%nat with(index+5)%nat by lia.
 replace(index+1+1+2)%nat with(index+4)%nat by lia.
 replace(index+1+1+1)%nat with(index+3)%nat by lia.
 replace(index+1+1)%nat with(index+2)%nat by lia.
 unfold escapeOneScalar,indexedFetch.
 change(Z.to_nat 1)with 1%nat;change(Z.to_nat 2)with 2%nat;
 change(Z.to_nat 3)with 3%nat;change(Z.to_nat 4)with 4%nat;change(Z.to_nat 5)with 5%nat.
 rewrite nat_eq_z;change(Z.of_nat 117)with 117.
 repeat first[reflexivity|progress cbn[option_map fst snd]|rewrite indexed_continuation_scalar|
  progress unfold indexedFetch|
  match goal with
  | |-context[if ?c then _ else _]=>destruct c
  | |-context[AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar4 ?a ?b ?c ?d]=>destruct(AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar4 a b c d)
  | |-context[escapeSurScalar ?f ?v]=>destruct(escapeSurScalar f v)
  end].
Qed.
Print Assumptions indexed_escape_scalar.
Print Assumptions indexed_continuation_scalar.
End AguaLFrontIndexedEscape.
