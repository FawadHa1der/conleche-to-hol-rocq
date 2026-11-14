(** Exact nonzero ROM slices used by Boolean and binder-info matching. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBoolCode AguaLFrontBinderCode AguaLFrontSourceMatchValue ScanTypes ScanCursorLiteral.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchTotal AguaLFrontMatchRange
 AguaLFrontBoolCode AguaLFrontBinderCode AguaLFrontSourceMatchValue ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMatchSlices.
Lemma true_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m boolLiteralBytes index(W 0)(W 4)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "true")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "true")(ScanTypes.bytes "false")m boolLiteralBytes index 0%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma false_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m boolLiteralBytes index(W 4)(W 5)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "false")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "false")(ScanTypes.bytes "")m boolLiteralBytes index 4%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma default_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 0)(W 8)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "default""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "default""")(ScanTypes.bytes "implicit""strictImplicit""instImplicit""abbrev""opaque""")m wordLiteralBytes index 0%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma implicit_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 8)(W 9)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "implicit""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "implicit""")(ScanTypes.bytes "strictImplicit""instImplicit""abbrev""opaque""")m wordLiteralBytes index 8%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma strict_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 17)(W 15)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "strictImplicit""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "strictImplicit""")(ScanTypes.bytes "instImplicit""abbrev""opaque""")m wordLiteralBytes index 17%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
Lemma instance_literal m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 matchValue m wordLiteralBytes index(W 32)(W 13)(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "instImplicit""")0).
Proof.
 intro Size;apply(literal_source(ScanTypes.bytes "instImplicit""")(ScanTypes.bytes "abbrev""opaque""")m wordLiteralBytes index 32%nat);
 try exact Size;vm_compute;repeat constructor;lia.
Qed.
End AguaLFrontSourceMatchSlices.
Print Assumptions AguaLFrontSourceMatchSlices.default_literal.
