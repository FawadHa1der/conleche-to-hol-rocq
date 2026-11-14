(** Complete physical escape refinement with actual modular cursors.  The
    source decoder's ordered failure removes the extra lookahead-room premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontInputModular
 AguaLFrontEscapeModel AguaLFrontEscapeFetch AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts
 AguaLFrontEscapeScalarRefinement AguaLFrontPhysicalEscape AguaLFrontIndexedModularEscape
 ScanCursor ScanFastEscapeOne ScanFastEscapeWord.
Import ListNotations X64Words AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontInputModular
 AguaLFrontEscapeModel AguaLFrontEscapeFetch AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts
 AguaLFrontEscapeScalarRefinement AguaLFrontPhysicalEscape AguaLFrontIndexedModularEscape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPhysicalEscapeModular.
Local Opaque word U W add wordWidthNat.
Lemma physical_modular_fetch m ending index offset : Z.of_nat ending<wordModulus -> 0<=offset ->
 escapeFetch m(W(Z.of_nat ending))(W(Z.of_nat index))offset=
 indexedModularFetch wordWidthNat(firstn ending(frontInput m))index offset.
Proof.
 intros End Offset;unfold escapeFetch,indexedModularFetch,ScanCursor.byteAt.
 replace offset with(Z.of_nat(Z.to_nat offset))at 1 by(rewrite Z2Nat.id;lia).
 apply front_input_modular_offset;exact End.
Qed.
Theorem physical_escape_modular m ending index : Z.of_nat ending<wordModulus ->
 escapeOneModel m(W(Z.of_nat ending))(W(Z.of_nat index))=
 indexedEscapeWords(ScanFastEscapeWord.escape wordWidthNat(firstn ending(frontInput m))index).
Proof.
 intro End;rewrite escape_one_scalar,indexed_modular_escape_scalar by exact word_width_positive.
 rewrite(escape_scalar_agree _ (indexedModularFetch wordWidthNat(firstn ending(frontInput m))index)) by
 (intros offset Bound;apply physical_modular_fetch;[exact End|lia]).
 destruct(escapeOneScalar(indexedModularFetch wordWidthNat(firstn ending(frontInput m))index))as[[cp consumed]|]eqn:Read;
 [|reflexivity].
 cbn[escapeScalarWords indexedEscapeWords option_map fst snd];f_equal.
 pose proof(escape_scalar_consumed _ _ _ Read)as Count.
 assert(Nonnegative:0<=consumed)by(destruct Count as[C|[C|C]];subst consumed;lia).
 rewrite <-word_natural_mod,add_word_constants,Nat2Z.inj_add,Z2Nat.id by exact Nonnegative;reflexivity.
Qed.
Theorem physical_escape_no_room m ending index : Z.of_nat ending<wordModulus ->
 (index<List.length(firstn ending(frontInput m)))%nat ->
 escapeOneModel m(W(Z.of_nat ending))(W(Z.of_nat index))=
 indexedEscapeWords(ScanFastEscapeOne.escape(firstn ending(frontInput m))index).
Proof.
 intros End Inside;rewrite physical_escape_modular by exact End.
 rewrite ScanFastEscapeWord.refines;[reflexivity| |exact Inside].
 rewrite firstn_length;pose proof(Nat.le_min_l ending(List.length(frontInput m))).
 pose proof word_width_unsigned;lia.
Qed.
Print Assumptions physical_escape_no_room.
End AguaLFrontPhysicalEscapeModular.
