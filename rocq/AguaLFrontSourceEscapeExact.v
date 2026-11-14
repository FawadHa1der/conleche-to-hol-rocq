(** The exact physical escape/source link requires no extra cursor room.
    Both decoded tails and a final unmatched backslash are covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontInputList AguaLFrontEscapeModel AguaLFrontPhysicalEscape
 AguaLFrontPhysicalEscapeModular AguaLFrontSourceEscapeResult ScanEscapeStep ScanFastEscapeSource.
Import ListNotations X64Words AguaLFrontInputList AguaLFrontEscapeModel AguaLFrontPhysicalEscape
 AguaLFrontPhysicalEscapeModular AguaLFrontSourceEscapeResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceEscapeExact.
Local Opaque word U W add.
Theorem physical_escape_source_exact m ending index d rest : Z.of_nat ending<wordModulus ->
 skipn(Datatypes.S index)(firstn ending(frontInput m))=d::rest ->
 eraseEscapeWords(firstn ending(frontInput m))
  (escapeOneModel m(W(Z.of_nat ending))(W(Z.of_nat index)))=ScanEscapeStep.afterSlash d rest.
Proof.
 intros End Suffix.
 assert(Inside:(index<List.length(firstn ending(frontInput m)))%nat).
 { pose proof(f_equal(@List.length nat)Suffix)as Length;rewrite length_skipn in Length;cbn[List.length]in Length;lia. }
 rewrite physical_escape_no_room by assumption.
 rewrite erase_indexed_escape.
 - apply ScanFastEscapeSource.afterSlash;exact Suffix.
 - rewrite firstn_length;pose proof(Nat.le_min_l ending(List.length(frontInput m)));lia.
Qed.
Theorem physical_escape_trailing m ending index : Z.of_nat ending<wordModulus ->
 (index<List.length(firstn ending(frontInput m)))%nat ->
 skipn(Datatypes.S index)(firstn ending(frontInput m))=[] ->
 escapeOneModel m(W(Z.of_nat ending))(W(Z.of_nat index))=[W 0;W 0;W 0].
Proof.
 intros End Inside Empty;rewrite physical_escape_no_room by assumption.
 rewrite ScanFastEscapeSource.trailing_slash by exact Empty;reflexivity.
Qed.
Print Assumptions physical_escape_source_exact.
End AguaLFrontSourceEscapeExact.
