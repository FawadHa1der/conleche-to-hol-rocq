(** Exact ROM slices and ordered literal selection for the hints scanner. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBinderCode AguaLFrontHintsCode AguaLFrontSourceMatchValue AguaLFrontSourceBool
 AguaLFrontSourceKeyInput ScanTypes ScanCursorLiteral.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBinderCode AguaLFrontHintsCode AguaLFrontSourceMatchValue AguaLFrontSourceBool AguaLFrontSourceKeyInput.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHintsLiterals.
Lemma abbrev_literal m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 45)(W 7)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "abbrev""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "abbrev""")(ScanTypes.bytes "opaque""")m wordLiteralBytes index 45%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma opaque_literal m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 52)(W 7)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "opaque""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "opaque""")(ScanTypes.bytes "")m wordLiteralBytes index 52%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Definition hintsChoice b i:nat:=
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "abbrev""")0 then i+8 else
 if ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "opaque""")0 then i+8 else O.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem hints_choice_source m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->U index+1<wordModulus ->
 binderChoice m index hintsCases=W(Z.of_nat(hintsChoice(frontInput m)(Z.to_nat(U index)))).
Proof.
 intros Size Room;cbn[binderChoice hintsCases];rewrite abbrev_literal,opaque_literal by exact Size.
 rewrite !match_word_nonzero.
 assert(Cursor:Z.to_nat(U(add index(W 1)))=(Z.to_nat(U index)+1)%nat).
 { change(Z.to_nat(U(add index(W(Z.of_nat 1))))=(Z.to_nat(U index)+1)%nat);apply add_natural;exact Room. }
 rewrite Cursor;unfold hintsChoice.
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;try reflexivity;apply(index_add_word index 8).
Qed.
End AguaLFrontSourceHintsLiterals.
Print Assumptions AguaLFrontSourceHintsLiterals.hints_choice_source.
