(** Every retained sub_rec word denotes the corresponding typed source
    field, including real sentinel numerals and proven string/list provenance. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordEntrySeenPayload AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceRecordSeenPayload AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas AguaLFrontSourceApplicationPayload AguaLFrontSourcePairPayloads AguaLFrontSourceTriplePayloads AguaLFrontSourceStringPayload AguaLFrontSourceConstantPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural AguaLFrontSourceLineRecordReaders AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceNumericObject AguaLFrontKeyOracle AguaLFrontSourceRecordEntry AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorProjExpr ScanCursorStrName ScanCursorNumName ScanCursorConstExpr.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordEntrySeenPayload AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceRecordSeenPayload AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas AguaLFrontSourceApplicationPayload AguaLFrontSourcePairPayloads AguaLFrontSourceTriplePayloads AguaLFrontSourceStringPayload AguaLFrontSourceConstantPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural AguaLFrontSourceLineRecordReaders AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceNumericObject AguaLFrontKeyOracle AguaLFrontSourceRecordEntry AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorProjExpr ScanCursorStrName ScanCursorNumName ScanCursorConstExpr.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineRecordPayload.
Definition RecordPayloadWords m pl a b c d:Prop:=match pl with
 |LPName(NRStr pre text)=>NaturalValue a pre /\ StringSpan m b c text
 |LPName(NRNum pre n)=>NaturalValue a pre /\ NaturalValue b n
 |LPExpr(ERApp fn arg)=>NaturalValue a fn /\ NaturalValue b arg
 |LPExpr(ERLam ty body)=>NaturalValue a ty /\ NaturalValue b body
 |LPExpr(ERForall ty body)=>NaturalValue a ty /\ NaturalValue b body
 |LPExpr(ERLet ty val body)=>NaturalValue a ty /\ NaturalValue c val /\ NaturalValue b body
 |LPExpr(ERProj ty idx st)=>NaturalValue a ty /\ NaturalValue c idx /\ NaturalValue b st
 |LPExpr(ERConst name us)=>NaturalValue d name /\ ListPointer m b us
 |_=>False end.
Theorem record_application_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kApp(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kApp 3 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorAppExpr.generic;intro Read.
 pose proof(source_record_entry_payload ScanCursorAppExpr.fields m kApp 3 AppPayload i (0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.application m)(application_payloads m Size)AguaLFrontSourceApplicationPayload.initial)as Related.
 destruct(scanObject ScanCursorAppExpr.fields 3 (0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 cbn[RecordPayloadWords ScanCursorAppExpr.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_lambda_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kLam(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kLam 15 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorLamExpr.generic;intro Read.
 pose proof(source_record_entry_payload ScanCursorLamExpr.fields m kLam 15 AppPayload i (0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.lambda m)(binder_payloads m Size)AguaLFrontSourceApplicationPayload.initial)as Related.
 destruct(scanObject ScanCursorLamExpr.fields 15 (0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 cbn[RecordPayloadWords ScanCursorLamExpr.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_forall_expression_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kForallE(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kForallE 15 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorForallExpr.generic;intro Read.
 pose proof(source_record_entry_payload ScanCursorForallExpr.fields m kForallE 15 AppPayload i (0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.forall_expression m)(forall_payloads m Size)AguaLFrontSourceApplicationPayload.initial)as Related.
 destruct(scanObject ScanCursorForallExpr.fields 15 (0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 cbn[RecordPayloadWords ScanCursorForallExpr.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_numeric_name_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kNum(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kNum 3 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite AguaLFrontSourceNumericObject.generic;intro Read.
 pose proof(source_record_entry_payload numFields m kNum 3 AppPayload i (0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.numeric_name m)(numeric_name_payloads m Size)AguaLFrontSourceApplicationPayload.initial)as Related.
 destruct(scanObject numFields 3 (0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 cbn[RecordPayloadWords ScanCursorNumName.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_let_expression_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kLetE(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kLetE 27 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorLetExpr.generic;intro Read.
 pose proof(source_record_entry_payload ScanCursorLetExpr.fields m kLetE 27 LetPayload i (0%nat,0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.let_expression m)(let_payloads m Size)let_initial)as Related.
 destruct(scanObject ScanCursorLetExpr.fields 27 (0%nat,0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 destruct state as[[x y]z].
 cbn[RecordPayloadWords ScanCursorLetExpr.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_projection_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kProj(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kProj 7 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorProjExpr.generic;intro Read.
 pose proof(source_record_entry_payload ScanCursorProjExpr.fields m kProj 7 ProjPayload i (0%nat,0%nat,0%nat)
 (AguaLFrontSourceRecordSchemas.projection m)(proj_payloads m Size)proj_initial)as Related.
 destruct(scanObject ScanCursorProjExpr.fields 7 (0%nat,0%nat,0%nat)(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly PayloadResult]in Related;
 destruct Related as[o[Values Related]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 destruct state as[[x y]z].
 cbn[RecordPayloadWords ScanCursorProjExpr.finish fst snd];unfold AppPayload,LetPayload,ProjPayload,TriplePayload in Related;cbn[fst snd]in Related;tauto.
Qed.
Theorem record_string_name_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kStr(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kStr 3 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorStrName.generic;intro Read.
 pose proof(source_record_entry_seen_payload ScanCursorStrName.fields m kStr 3 (StrPayload m) i (0%nat,[])
 (AguaLFrontSourceRecordSchemas.string_name m)(string_payloads m Size)(AguaLFrontSourceStringPayload.initial m))as Related.
 destruct(scanObject ScanCursorStrName.fields 3 (0%nat,[])(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly SeenPayloadResult]in Related;
 destruct Related as[seen[o[Required[Values Related]]]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 unfold StrPayload in Related;destruct Related as[Number Span];specialize(Span(required_three seen Required)).
 cbn[RecordPayloadWords ScanCursorStrName.finish fst snd];split;assumption.
Qed.
Theorem record_constant_payload m i pl ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse kConst(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m kConst 3 i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intro Size;unfold lineRecordParse;cbn[ScanCursorPayload.readers];rewrite ScanCursorConstExpr.generic;intro Read.
 pose proof(source_record_entry_seen_payload ScanCursorConstExpr.fields m kConst 3 (ConstPayload m) i (0%nat,[])
 (AguaLFrontSourceRecordSchemas.constant m)(constant_payloads m Size)(AguaLFrontSourceConstantPayload.initial m))as Related.
 destruct(scanObject ScanCursorConstExpr.fields 3 (0%nat,[])(frontInput m)i)as[state endpoint|tag error]eqn:Object;
 cbn[mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 cbn[successOnly SeenPayloadResult]in Related;
 destruct Related as[seen[o[Required[Values Related]]]].
 exists(payload0 o),(payload1 o),(payload2 o),(payload3 o);split;[exact Values|].
 unfold ConstPayload in Related;destruct Related as[Number Span];specialize(Span(required_three seen Required)).
 cbn[RecordPayloadWords ScanCursorConstExpr.finish fst snd];split;assumption.
Qed.
Theorem line_record_payload m key i pl ending:RecordKind key->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineRecordParse key(frontInput m)i=Success pl ending->
 exists a b c d,sourceRecord m key(recordMask key)i=[W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 destruct key;cbn[RecordKind];intro Kind;try contradiction;cbn[recordMask];
 first[apply record_application_payload|apply record_lambda_payload|apply record_forall_expression_payload|apply record_numeric_name_payload|apply record_let_expression_payload|apply record_projection_payload|apply record_string_name_payload|apply record_constant_payload].
Qed.
Theorem line_record_value_payload m key i pl ending:RecordKind key->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat i<wordModulus->
 lineRecordParse key(frontInput m)i=Success pl ending->
 exists a b c d,recordValue m(W(Z.of_nat i))(W(Z.of_nat(keyCode key)))(W(Z.of_nat(recordMask key)))=
 [W(Z.of_nat ending);a;b;c;d] /\ RecordPayloadWords m pl a b c d.
Proof.
 intros Kind Size Index Read;rewrite record_value_source by(first[exact Size|apply record_mask_bound]).
 rewrite word_constant_value by lia;rewrite Nat2Z.id;apply line_record_payload;assumption.
Qed.
End AguaLFrontSourceLineRecordPayload.
Print Assumptions AguaLFrontSourceLineRecordPayload.line_record_payload.
