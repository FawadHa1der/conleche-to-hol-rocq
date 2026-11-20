(** Complete actual emitted key dispatch into concrete typed source line
    field transitions. All eight groups are discharged, including unknown keys. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontNatListTotal AguaLFrontRecNatInvocation AguaLFrontQuotedNatCode AguaLFrontBracedInvocation
 AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders
 AguaLFrontSourceLineIndex AguaLFrontSourceLineScalar AguaLFrontSourceLinePair AguaLFrontSourceLineName AguaLFrontSourceLineExpression AguaLFrontSourceLineLiteral AguaLFrontSourceLineDeclaration AguaLFrontSourceLineMeta ScanTypes ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontNatListTotal AguaLFrontRecNatInvocation AguaLFrontQuotedNatCode AguaLFrontBracedInvocation
 AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders
 AguaLFrontSourceLineIndex AguaLFrontSourceLineScalar AguaLFrontSourceLinePair AguaLFrontSourceLineName AguaLFrontSourceLineExpression AguaLFrontSourceLineLiteral AguaLFrontSourceLineDeclaration AguaLFrontSourceLineMeta ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineFields.
Definition sourceLineReaders:LineRecReaders:={|
 lineListReader:=natListValue;linePairReader:=recNatValue;lineRecordReader:=recordValue;
 lineQuotedReader:=quotedNatValue;lineStringReader:=sourceScanString;
 lineDeclReader:=lineDeclarationValue;lineMetaReader:=bracedValue|}.
Local Opaque sourceLineReaders lineKeyModel.
Theorem line_fields_source m s i want kind index pl position start key q t:
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineRecDispatchModel sourceLineReaders(lineSourceMember s(MemberField position key start))=(q,t)->
 LineFieldPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)q t.
Proof.
 intros Frame Size Kind Bounds Run;rewrite line_dispatch_source_key in Run;destruct key.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kUnknown start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kAll start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kApp q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kArg start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kAxiom q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kBinderInfo start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kBody start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_scalar_source sourceLineReaders m s i want kind index pl position start kBvar q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kCidx start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kConst q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kCtor start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kCtors start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kDef q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kFn start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kForallE q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kHints start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kI start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kIdx start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_index_source sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIe q t Frame Size Kind Bounds Run).
 - exact(line_index_source sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIl q t Frame Size Kind Bounds Run).
 - exact(line_pair_source sourceLineReaders m s i want kind index pl position start kImax q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_index_source sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIn q t Frame Size Kind Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kInduct start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kInductive q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kIsRec start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kIsReflexive start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kIsUnsafe start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kK start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kKind start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kLam q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kLetE q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kLevelParams start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_pair_source sourceLineReaders m s i want kind index pl position start kMax q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_meta_source sourceLineReaders m s i want kind index pl position start q t eq_refl Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kName start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_literal_source sourceLineReaders m s i want kind index pl position start kNatVal q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNfields start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNondep start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_name_source sourceLineReaders m s i want kind index pl position start kNum q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumFields start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumIndices start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumMinors start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumMotives start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumNested start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kNumParams start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kOpaque q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_scalar_source sourceLineReaders m s i want kind index pl position start kParam q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kPre start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_expression_source sourceLineReaders m s i want kind index pl position start kProj q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kQuot q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kRecs start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kRegular start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kRhs start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kRules start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kSafety start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_scalar_source sourceLineReaders m s i want kind index pl position start kSort q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_name_source sourceLineReaders m s i want kind index pl position start kStr q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_literal_source sourceLineReaders m s i want kind index pl position start kStrVal q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kStruct start))=(q,t))in Run;inversion Run;reflexivity.
 - exact(line_scalar_source sourceLineReaders m s i want kind index pl position start kSucc q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - exact(line_declaration_source sourceLineReaders m s i want kind index pl position start kThm q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Frame Size Bounds Run).
 - change((Returned lineRecError,lineSourceMember s(MemberField position kType start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kTypeName start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kTypes start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kUs start))=(q,t))in Run;inversion Run;reflexivity.
 - change((Returned lineRecError,lineSourceMember s(MemberField position kValue start))=(q,t))in Run;inversion Run;reflexivity.
Qed.
End AguaLFrontSourceLineFields.
Print Assumptions AguaLFrontSourceLineFields.line_fields_source.
