(** Actual physical esc_one and the indexed source decoder have identical
    success/error results and cursors.  The finite lookahead room is explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontByteIn AguaLFrontInputList AguaLFrontInputOffset
 AguaLFrontEscapeModel AguaLFrontEscapeFetch AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts
 AguaLFrontEscapeScalarRefinement AguaLFrontIndexedEscape ScanCursor ScanFastEscapeOne.
Import ListNotations X64Words AguaLFrontByteIn AguaLFrontInputList AguaLFrontInputOffset
 AguaLFrontEscapeModel AguaLFrontEscapeFetch AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts
 AguaLFrontEscapeScalarRefinement AguaLFrontIndexedEscape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPhysicalEscape.
Local Opaque word U W add.
Lemma physical_escape_fetch m ending index offset : Z.of_nat ending<wordModulus ->
 Z.of_nat(index+11)<wordModulus -> 1<=offset<=11 ->
 escapeFetch m (W(Z.of_nat ending))(W(Z.of_nat index)) offset=
 indexedFetch(firstn ending(frontInput m))index offset.
Proof.
 intros End Room Offset;unfold escapeFetch,indexedFetch,ScanCursor.byteAt.
 replace offset with (Z.of_nat(Z.to_nat offset)) at 1 by (rewrite Z2Nat.id;lia).
 apply front_input_offset;[exact End|rewrite Nat2Z.inj_add,Z2Nat.id by lia;lia].
Qed.
Definition indexedEscapeWords (decoded:option(Z*nat)) := match decoded with
 | None=>[W 0;W 0;W 0]
 | Some(cp,next)=>[W 1;W cp;W(Z.of_nat next)] end.
Theorem physical_escape_indexed m ending index : Z.of_nat ending<wordModulus ->
 Z.of_nat(index+11)<wordModulus ->
 escapeOneModel m (W(Z.of_nat ending))(W(Z.of_nat index))=
 indexedEscapeWords(ScanFastEscapeOne.escape(firstn ending(frontInput m))index).
Proof.
 intros End Room;rewrite escape_one_scalar,indexed_escape_scalar.
 rewrite(escape_scalar_agree _ (indexedFetch(firstn ending(frontInput m))index)) by
 (intros offset Bound;apply physical_escape_fetch;assumption).
 destruct(escapeOneScalar(indexedFetch(firstn ending(frontInput m))index))as[[cp consumed]|]eqn:Read;
 [|reflexivity].
 cbn[escapeScalarWords indexedEscapeWords option_map fst snd];f_equal.
 pose proof(escape_scalar_consumed _ _ _ Read)as Count.
 assert(Nonnegative:0<=consumed)by (destruct Count as[C|[C|C]];subst consumed;lia).
 assert(Small:consumed<wordModulus)by (destruct Count as[C|[C|C]];subst consumed;unfold wordModulus;lia).
 replace consumed with (Z.of_nat(Z.to_nat consumed)) at 1 by (rewrite Z2Nat.id;lia).
 rewrite front_index_add by (rewrite ?Z2Nat.id by lia;lia);reflexivity.
Qed.
Print Assumptions physical_escape_indexed.
End AguaLFrontPhysicalEscape.
