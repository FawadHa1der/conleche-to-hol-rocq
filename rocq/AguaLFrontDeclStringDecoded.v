(** The original byte comparison plus exact body length identifies the
    source string value for every accepted declaration literal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList
 AguaLFrontDeclStringCode AguaLFrontDeclStringLiterals AguaLFrontDeclLiteralSlice AguaLFrontSourceStringBody
 AguaLFrontSourceBool AguaLFrontMatchTotal AguaLFrontMatchRange
 Scan ScanTypes ScanCursorResult ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList
 AguaLFrontDeclStringCode AguaLFrontDeclStringLiterals AguaLFrontDeclLiteralSlice AguaLFrontSourceStringBody
 AguaLFrontSourceBool AguaLFrontMatchTotal AguaLFrontMatchRange ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringDecoded.
Lemma declaration_literal_unescape literal:
 Scan.unescape(declarationLiteralText literal)=Some(declarationLiteralText literal).
Proof. destruct literal;reflexivity. Qed.
Local Opaque word byte U W B UB eqb add.
Theorem matched_declaration_literal m index text ending literal:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanFastString.scanString(frontInput m)index=Success text ending->
 eqb(sub(sub(W(Z.of_nat ending))(W 1))(add(W(Z.of_nat index))(W 1)))
  (W(Z.of_nat(List.length(declarationLiteralText literal))))=true->
 negb(eqb(matchValue m declarationLiteralBytes(add(W(Z.of_nat index))(W 1))
  (W(Z.of_nat(declarationLiteralOffset literal)))(W(Z.of_nat(List.length(declarationLiteralText literal))))(W 0))(W 0))=true->
 text=declarationLiteralText literal.
Proof.
 intros Size Read Count Matched.
 destruct(source_string_body _ _ _ _ Read)as[closing[Ending[Before[Last[Decoded Valid]]]]];subst ending.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(First:add(W(Z.of_nat index))(W 1)=W(Z.of_nat(index+1))).
 { rewrite add_word_constants;f_equal;lia. }
 assert(End:sub(W(Z.of_nat(closing+1)))(W 1)=W(Z.of_nat closing)).
 { unfold sub;rewrite word_constant_value by lia;change(U(W 1))with 1;f_equal;lia. }
 rewrite First,End in Count;rewrite First in Matched.
 apply eqb_spec in Count;pose proof(f_equal U Count)as Numeric.
 rewrite sub_unsigned,!word_constant_value in Numeric by
  (first[lia|destruct literal;cbn[declarationLiteralText List.length];unfold wordModulus;lia]).
 rewrite Z.mod_small in Numeric by lia.
 rewrite word_constant_value in Numeric by(destruct literal;vm_compute;split;congruence).
 assert(BodyLength:(closing-(index+1)=List.length(declarationLiteralText literal))%nat)by lia.
 rewrite declaration_literal_source in Matched by lia;rewrite match_word_nonzero in Matched.
 rewrite word_constant_value in Matched by lia;rewrite Nat2Z.id in Matched.
 pose proof(literal_exact_slice(frontInput m)(index+1)(declarationLiteralText literal)Matched)as Slice.
 rewrite BodyLength,Slice,declaration_literal_unescape in Decoded;injection Decoded;congruence.
Qed.
End AguaLFrontDeclStringDecoded.
Print Assumptions AguaLFrontDeclStringDecoded.matched_declaration_literal.
