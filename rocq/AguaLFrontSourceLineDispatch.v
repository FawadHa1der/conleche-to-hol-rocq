(** The emitted word-key decision tree selects the exact source branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyOracle AguaLFrontSourceMemberView AguaLFrontSourceLineState
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontLineRecStructured AguaLFrontLineRecExpression
 AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration AguaLFrontLineRecMeta AguaLFrontLineRecDispatch ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontKeyOracle AguaLFrontSourceMemberView AguaLFrontSourceLineState
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontLineRecStructured AguaLFrontLineRecExpression
 AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration AguaLFrontLineRecMeta AguaLFrontLineRecDispatch ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontSourceLineDispatch.
Definition lineKeyModel readers key s:=match key with
 |kIn|kIl|kIe=>lineRecIndexModel s
 |kBvar|kSort|kSucc|kParam=>lineRecScalarModel s
 |kMax|kImax=>lineRecPairModel(lineListReader readers)(linePairReader readers)s
 |kStr|kNum=>lineRecNameModel(lineRecordReader readers)s
 |kApp|kLam|kForallE|kLetE|kConst|kProj=>lineRecExprModel(lineRecordReader readers)s
 |kNatVal|kStrVal=>lineRecLiteralModel(lineQuotedReader readers)(lineStringReader readers)s
 |kAxiom|kDef|kThm|kOpaque|kQuot|kInductive=>lineRecDeclModel(lineDeclReader readers)s
 |kMeta=>lineRecMetaModel(lineMetaReader readers)s
 |_ =>(Returned lineRecError,s)end.
Local Opaque lineRecIndexModel lineRecScalarModel lineRecPairModel lineRecNameModel lineRecExprModel
 lineRecLiteralModel lineRecDeclModel lineRecMetaModel.
Theorem line_dispatch_source_key readers s position key start:
 lineRecDispatchModel readers(lineSourceMember s(MemberField position key start))=
 lineKeyModel readers key(lineSourceMember s(MemberField position key start)).
Proof. destruct key;reflexivity. Qed.
End AguaLFrontSourceLineDispatch.
Print Assumptions AguaLFrontSourceLineDispatch.line_dispatch_source_key.
