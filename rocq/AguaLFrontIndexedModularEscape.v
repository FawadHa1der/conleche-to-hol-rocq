(** Exact scalar view of the indexed decoder with modular cursor arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontEscapeScalar AguaLFrontSourceSimpleEscape AguaLFrontIndexedEscape
 AguaLFrontModularOffset AguaLFrontModularHexScalar ScanCursor ScanFastEscapeOne
 ScanFastHexWord ScanFastSurrogateWord ScanFastContinuationWord ScanFastEscapeWord.
Import AguaLFrontEscapeScalar AguaLFrontSourceSimpleEscape AguaLFrontIndexedEscape
 AguaLFrontModularOffset AguaLFrontModularHexScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIndexedModularEscape.
Definition indexedModularFetch width bytes index offset:=
 Z.of_nat(ScanCursor.byteAt bytes((index+Z.to_nat offset)mod width)).
Lemma indexed_modular_continuation_scalar width bytes index high : (0<width)%nat ->
 ScanFastContinuationWord.continuation width bytes((index+6)mod width)high=
 let result:=escapeSurScalar(indexedModularFetch width bytes index)high in
 (fst result,((index+Z.to_nat(snd result))mod width)%nat).
Proof.
 intro Width;unfold ScanFastContinuationWord.continuation,escapeSurScalar,indexedModularFetch.
 rewrite indexed_word_hex3_scalar by exact Width.
 rewrite !modular_add by exact Width.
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
f_equal;change(Z.to_nat 12)with 12%nat.
 replace((index+10)mod width+1+1)%nat with((index+10)mod width+2)%nat by lia.
 rewrite modular_add by exact Width;f_equal;lia.
Qed.
Theorem indexed_modular_escape_scalar width bytes index : (0<width)%nat ->
 ScanFastEscapeWord.escape width bytes index=
 option_map(fun result=>(fst result,((index+Z.to_nat(snd result))mod width)%nat))
   (escapeOneScalar(indexedModularFetch width bytes index)).
Proof.
 intro Width;unfold ScanFastEscapeWord.escape;rewrite indexed_simple_scalar,indexed_word_hex4_scalar by exact Width.
 rewrite !modular_add by exact Width.
 replace(index+1+1+1+1+1+1)%nat with(index+6)%nat by lia.
 replace(index+1+1+3)%nat with(index+5)%nat by lia.
 replace(index+1+1+2)%nat with(index+4)%nat by lia.
 replace(index+1+1+1)%nat with(index+3)%nat by lia.
 replace(index+1+1)%nat with(index+2)%nat by lia.
 replace (((index+3+1)mod width+1+1)mod width)%nat with((index+6)mod width)%nat by
 (replace((index+3+1)mod width+1+1)%nat with((index+3+1)mod width+2)%nat by lia;
 rewrite modular_add by exact Width;f_equal;lia).
 unfold escapeOneScalar,indexedModularFetch.
 change(Z.to_nat 1)with 1%nat;change(Z.to_nat 2)with 2%nat;
 change(Z.to_nat 3)with 3%nat;change(Z.to_nat 4)with 4%nat;change(Z.to_nat 5)with 5%nat.
 rewrite nat_eq_z;change(Z.of_nat 117)with 117.
 repeat first[reflexivity|progress cbn[option_map fst snd]|rewrite indexed_modular_continuation_scalar by exact Width|
  progress unfold indexedModularFetch|
  match goal with
  | |-context[if ?c then _ else _]=>destruct c
  | |-context[AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar4 ?a ?b ?c ?d]=>destruct(AguaLFrontHexScalar.AguaLFrontHexScalar.hexScalar4 a b c d)
  | |-context[escapeSurScalar ?f ?v]=>destruct(escapeSurScalar f v)
  end].
Qed.
Print Assumptions indexed_modular_escape_scalar.
End AguaLFrontIndexedModularEscape.
