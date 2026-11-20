(** Complete actual key dispatch preserves source numeric and string/list payload provenance across all eight branch groups. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontNatListTotal AguaLFrontRecNatInvocation AguaLFrontQuotedNatCode AguaLFrontBracedInvocation
 AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberView
 AguaLFrontNatSpanLinePayload AguaLFrontSourceLineFields AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders
 AguaLFrontNatSpanLineIndexPayload AguaLFrontNatSpanLineScalarPayload AguaLFrontNatSpanLinePairPayload AguaLFrontNatSpanLineNamePayload AguaLFrontNatSpanLineExpressionPayload AguaLFrontNatSpanLineLiteralPayload AguaLFrontNatSpanLineDeclarationPayload AguaLFrontNatSpanLineMetaPayload ScanTypes ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontNatListTotal AguaLFrontRecNatInvocation AguaLFrontQuotedNatCode AguaLFrontBracedInvocation
 AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberView
 AguaLFrontNatSpanLinePayload AguaLFrontSourceLineFields AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders
 AguaLFrontNatSpanLineIndexPayload AguaLFrontNatSpanLineScalarPayload AguaLFrontNatSpanLinePairPayload AguaLFrontNatSpanLineNamePayload AguaLFrontNatSpanLineExpressionPayload AguaLFrontNatSpanLineLiteralPayload AguaLFrontNatSpanLineDeclarationPayload AguaLFrontNatSpanLineMetaPayload ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineFieldsPayload.
Local Opaque sourceLineReaders lineKeyModel.
Theorem natspan_line_fields_payload m s i want kind index pl position start key q t:
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineRecDispatchModel sourceLineReaders(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros Payload Frame Size Kind Bounds Run;rewrite line_dispatch_source_key in Run;destruct key.
 - exact I.
 - exact I.
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kApp q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kAxiom q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact(natspan_line_scalar_payload sourceLineReaders m s i want kind index pl position start kBvar q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kConst q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kDef q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kForallE q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact I.
 - exact(natspan_line_index_payload sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIe q t Payload Frame Size Kind Bounds Run).
 - exact(natspan_line_index_payload sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIl q t Payload Frame Size Kind Bounds Run).
 - exact(natspan_line_pair_payload sourceLineReaders m s i want kind index pl position start kImax q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_index_payload sourceLineReaders ScanCursorPayload.readers m s i want kind index pl position start IdxIn q t Payload Frame Size Kind Bounds Run).
 - exact I.
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kInductive q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kLam q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kLetE q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_pair_payload sourceLineReaders m s i want kind index pl position start kMax q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_meta_payload sourceLineReaders m s i want kind index pl position start q t eq_refl Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_literal_payload sourceLineReaders m s i want kind index pl position start kNatVal q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact(natspan_line_name_payload sourceLineReaders m s i want kind index pl position start kNum q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kOpaque q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_scalar_payload sourceLineReaders m s i want kind index pl position start kParam q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_expression_payload sourceLineReaders m s i want kind index pl position start kProj q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kQuot q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact(natspan_line_scalar_payload sourceLineReaders m s i want kind index pl position start kSort q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_name_payload sourceLineReaders m s i want kind index pl position start kStr q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_literal_payload sourceLineReaders m s i want kind index pl position start kStrVal q t eq_refl eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact(natspan_line_scalar_payload sourceLineReaders m s i want kind index pl position start kSucc q t ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact(natspan_line_declaration_payload sourceLineReaders m s i want kind index pl position start kThm q t eq_refl ltac:(cbv [AguaLFrontSourceLineLiteralReaders.AguaLFrontSourceLineLiteralReaders.LineLiteralKey LineDeclarationKey];intuition congruence)Payload Frame Size Bounds Run).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - exact I.
Qed.
End AguaLFrontNatSpanLineFieldsPayload.
Print Assumptions AguaLFrontNatSpanLineFieldsPayload.natspan_line_fields_payload.
