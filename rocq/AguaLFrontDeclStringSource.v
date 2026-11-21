(** Accepted physical safety and quotient codes identify the complete source
    string, with its decoded body and exact closing position. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclStringCode
 AguaLFrontDeclStringAccepted AguaLFrontDeclStringLiterals AguaLFrontDeclStringDecoded
 ScanTypes ScanCursorResult ScanFastString.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclStringCode
 AguaLFrontDeclStringAccepted AguaLFrontDeclStringLiterals AguaLFrontDeclStringDecoded ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringSource.
Local Opaque word byte U W eqb add sub.
Theorem decl_string_safe_source m classes index text ending:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanFastString.scanString(frontInput m)index=Success text ending->
 declStringCodeValue m classes declarationLiteralBytes
  (add(W(Z.of_nat index))(W 1))(sub(W(Z.of_nat ending))(W 1))(W 54)=W 1->
 text=ScanTypes.bytes "safe".
Proof.
 intros Size Source Code;destruct(decl_string_safe_accepted _ _ _ _ _ Code)as[Count Matched].
 exact(matched_declaration_literal m index text ending LiteralSafe Size Source Count Matched).
Qed.
Definition QuotientText code text:=
 (code=W 1/\text=ScanTypes.bytes "type")\/
 (code=W 2/\text=ScanTypes.bytes "ctor")\/
 (code=W 3/\text=ScanTypes.bytes "lift")\/
 (code=W 4/\text=ScanTypes.bytes "ind").
Theorem decl_string_quotient_source m classes index text ending code:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanFastString.scanString(frontInput m)index=Success text ending->
 declStringCodeValue m classes declarationLiteralBytes
  (add(W(Z.of_nat index))(W 1))(sub(W(Z.of_nat ending))(W 1))(W 28)=code->
 1<=U code<=4->QuotientText code text.
Proof.
 intros Size Source Code Bound.
 destruct(decl_string_quotient_accepted _ _ _ _ _ _ Code Bound)
  as[[Value[Count Matched]]|[[Value[Count Matched]]|[[Value[Count Matched]]|[Value[Count Matched]]]]].
 - left;split;[exact Value|exact(matched_declaration_literal m index text ending LiteralType Size Source Count Matched)].
 - right;left;split;[exact Value|exact(matched_declaration_literal m index text ending LiteralCtor Size Source Count Matched)].
 - right;right;left;split;[exact Value|exact(matched_declaration_literal m index text ending LiteralLift Size Source Count Matched)].
 - right;right;right;split;[exact Value|exact(matched_declaration_literal m index text ending LiteralInd Size Source Count Matched)].
Qed.
End AguaLFrontDeclStringSource.
Print Assumptions AguaLFrontDeclStringSource.decl_string_safe_source.
Print Assumptions AguaLFrontDeclStringSource.decl_string_quotient_source.
