(** Exact concrete declaration values used by line_rec, connected to all
    six direct source declaration payload parsers, including nested blocks. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclSchemas AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontLineRecDeclaration
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceSubEnd AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceTextDecl AguaLFrontSourceInductiveDecl AguaLFrontSourceContainerBounds
 ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorPayload
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl ScanCursorIndDecl.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclSchemas AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontLineRecDeclaration
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceSubEnd AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceTextDecl AguaLFrontSourceInductiveDecl AguaLFrontSourceContainerBounds ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineDeclReaders.
Definition LineDeclarationKey key:=key=kAxiom\/key=kDef\/key=kThm\/key=kOpaque\/key=kQuot\/key=kInductive.
Definition lineDeclParse key b i:=match key with
 |kAxiom=>ScanCursorObject.mapResult LPDecl(ScanCursorAxiomDecl.scanAxiomDecl b i)
 |kDef=>ScanCursorObject.mapResult LPDecl(ScanCursorDefDecl.scanDefDecl b i)
 |kThm=>ScanCursorObject.mapResult LPDecl(ScanCursorThmDecl.scanThmDecl b i)
 |kOpaque=>ScanCursorObject.mapResult LPDecl(ScanCursorOpaqueDecl.scanOpaqueDecl b i)
 |kQuot=>ScanCursorObject.mapResult LPDecl(ScanCursorQuotDecl.scanQuotDecl b i)
 |kInductive=>ScanCursorObject.mapResult LPDecl(ScanCursorIndDecl.scanIndDecl b i)
 |_=>Failure unknownKey i end.
Definition lineDeclarationValue name:=if String.eqb name "scan_axiom"then declWordValue primitiveDeclRead axiomFields 15 else
 if String.eqb name "scan_def"then defValue else
 if String.eqb name "scan_thm"then declWordValue primitiveDeclRead thmFields 30 else
 if String.eqb name "scan_opaque"then declWordValue primitiveDeclRead opaqueFields 62 else
 if String.eqb name "scan_quot"then quotValue else
 indValue.
Lemma line_declaration_field_shape b position key start kind index pl:LineDeclarationKey key->
 lineSourceField ScanCursorPayload.readers b position key start kind index pl=
 if negb(isAbsent pl)then LineSourceDone else
 match lineDeclParse key b start with
 |Failure _ _=>LineSourceDone
 |Success payload endpoint=>if Nat.ltb position endpoint then LineSourceMore endpoint kind index payload else LineSourceDone end.
Proof. intros[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;reflexivity. Qed.
Lemma declaration_parse_bounds b key i payload endpoint:LineDeclarationKey key->
 lineDeclParse key b i=Success payload endpoint->
 (i<endpoint<=List.length b)%nat/\linePayloadKind payload=4%nat.
Proof.
 intros[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;unfold lineDeclParse;intro Read.
 all:try rewrite ScanCursorAxiomDecl.generic in Read.
 all:try rewrite ScanCursorDefDecl.generic in Read.
 all:try rewrite ScanCursorThmDecl.generic in Read.
 all:try rewrite ScanCursorOpaqueDecl.generic in Read.
 all:try rewrite ScanCursorQuotDecl.generic in Read.
 all:try rewrite ScanCursorIndDecl.generic in Read.
 all:match type of Read with context[ScanCursorObject.scanObject ?fields ?required ?initial ?input ?start]=>
 destruct(ScanCursorObject.scanObject fields required initial input start)as[next ending|tag error]eqn:Object end;
 cbn[ScanCursorObject.mapResult]in Read;try discriminate;inversion Read;subst payload endpoint;
 split;[eapply object_success_bounds;exact Object|reflexivity].
Qed.
Local Opaque word byte U W eqb declWordValue defValue quotValue indValue.
Theorem line_declaration_endpoint m key start:LineDeclarationKey key->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat start<wordModulus->
 lineDeclarationValue(lineDeclName(W(Z.of_nat(keyCode key))))m(W(Z.of_nat start))=
 W(Z.of_nat(readerEnd(lineDeclParse key(frontInput m)start))).
Proof.
 intros[Key|[Key|[Key|[Key|[Key|Key]]]]]Size Start;subst key;unfold lineDeclParse;rewrite mapped_endpoint.
 - change(declWordValue primitiveDeclRead axiomFields 15 m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorAxiomDecl.scanAxiomDecl(frontInput m)start)))).
   rewrite axiom_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(defValue m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorDefDecl.scanDefDecl(frontInput m)start)))).
   rewrite def_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(declWordValue primitiveDeclRead thmFields 30 m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorThmDecl.scanThmDecl(frontInput m)start)))).
   rewrite thm_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(declWordValue primitiveDeclRead opaqueFields 62 m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorOpaqueDecl.scanOpaqueDecl(frontInput m)start)))).
   rewrite opaque_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(quotValue m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorQuotDecl.scanQuotDecl(frontInput m)start)))).
   rewrite quot_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(indValue m(W(Z.of_nat start))=W(Z.of_nat(readerEnd(ScanCursorIndDecl.scanIndDecl(frontInput m)start)))).
   rewrite ind_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
Qed.
End AguaLFrontSourceLineDeclReaders.
Print Assumptions AguaLFrontSourceLineDeclReaders.line_declaration_endpoint.
