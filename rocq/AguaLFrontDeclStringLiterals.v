(** The exact original declaration ROM comparisons agree with the source
    literal matcher, including the three-byte inductive quotient spelling. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclStringCode
 AguaLFrontMatchTotal AguaLFrontMatchRange AguaLFrontSourceMatchValue ScanTypes ScanCursorLiteral.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclStringCode
 AguaLFrontMatchTotal AguaLFrontMatchRange AguaLFrontSourceMatchValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringLiterals.
Inductive DeclarationLiteral:=LiteralSafe|LiteralType|LiteralCtor|LiteralLift|LiteralInd.
Definition declarationLiteralText literal:=match literal with
 |LiteralSafe=>ScanTypes.bytes "safe"|LiteralType=>ScanTypes.bytes "type"|LiteralCtor=>ScanTypes.bytes "ctor"
 |LiteralLift=>ScanTypes.bytes "lift"|LiteralInd=>ScanTypes.bytes "ind"end.
Definition declarationLiteralOffset literal:=match literal with
 |LiteralSafe=>0%nat|LiteralType=>4%nat|LiteralCtor=>8%nat|LiteralLift=>12%nat|LiteralInd=>16%nat end.
Definition declarationLiteralSuffix literal:=match literal with
 |LiteralSafe=>ScanTypes.bytes "typectorliftind"|LiteralType=>ScanTypes.bytes "ctorliftind"
 |LiteralCtor=>ScanTypes.bytes "liftind"|LiteralLift=>ScanTypes.bytes "ind"|LiteralInd=>[]end.
Theorem declaration_literal_source literal m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 matchValue m declarationLiteralBytes index(W(Z.of_nat(declarationLiteralOffset literal)))
  (W(Z.of_nat(List.length(declarationLiteralText literal))))(W 0)=
 matchBoolWord(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(declarationLiteralText literal)0).
Proof.
 intro Size;apply(literal_source(declarationLiteralText literal)(declarationLiteralSuffix literal)
  m declarationLiteralBytes index(declarationLiteralOffset literal));try exact Size;
 destruct literal;vm_compute;repeat constructor;lia.
Qed.
End AguaLFrontDeclStringLiterals.
Print Assumptions AguaLFrontDeclStringLiterals.declaration_literal_source.
