(** Actual quoted-number and string-literal line storage preserves the source numeric value or exact source string read span. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecLiteral AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineLiteralReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontNatSpanLinePayload AguaLFrontNatLiteralSpan AguaLFrontSourceQuotedPayload AguaLFrontSourceStringPayload AguaLFrontReadNatValue ScanCursorObject ScanCursorQuotedNat ScanFastString
 ScanTypes ScanCursorResult ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecLiteral AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineLiteralReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontNatSpanLinePayload AguaLFrontNatLiteralSpan AguaLFrontSourceQuotedPayload AguaLFrontSourceStringPayload AguaLFrontReadNatValue ScanCursorObject ScanCursorQuotedNat ScanFastString ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineLiteralPayload.
Lemma natspan_literal_payload_words m key start ending payload:
 LineLiteralKey key->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 lineLiteralParse key(frontInput m)start=Success payload ending->
 NatSpanPayloadWords m payload(if eqb(W(Z.of_nat(keyCode key)))(W 35)then W 16 else W 17)
 (if eqb(W(Z.of_nat(keyCode key)))(W 35)then
 readNatValue m(add(W(Z.of_nat start))(W 1))(sub(W(Z.of_nat ending))(W 1))else W 0)
 (add(W(Z.of_nat start))(W 1))(sub(W(Z.of_nat ending))(W 1)).
Proof.
 intros[Key|Key]Size;subst key;unfold lineLiteralParse.
 - destruct(ScanCursorQuotedNat.scanQuotedNat(frontInput m)start)as[value endpoint|tag error]eqn:Read;
   cbn[ScanCursorObject.mapResult];intro Run;try discriminate;injection Run as Payload End;subst payload ending.
   split;[reflexivity|];split;[apply quoted_payload;assumption|].
   exists start,endpoint;split;[exact Read|];split;reflexivity.
 - destruct(ScanFastString.scanString(frontInput m)start)as[value endpoint|tag error]eqn:Read;
   cbn[ScanCursorObject.mapResult];intro Run;try discriminate;injection Run as Payload End;subst payload ending.
   split;[reflexivity|exists start,endpoint;repeat split;reflexivity||assumption].
Qed.
Local Opaque word byte U W eqb quotedNatValue sourceScanString lineLiteralParse.
Theorem natspan_line_literal_payload readers m s i want kind index pl position start key q t:
 lineQuotedReader readers=quotedNatValue->lineStringReader readers=sourceScanString->LineLiteralKey key->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros Quoted String Keys[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Model:forall ready,lineKeyModel readers key ready=
 lineRecLiteralModel(lineQuotedReader readers)(lineStringReader readers)ready)
 by(intro ready;destruct Keys as[Key|Key];subst key;reflexivity).
 rewrite Model,line_literal_field_shape by exact Keys;unfold lineRecLiteralModel;
 cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero,Quoted,String;fold(literalWordEnd m key start).
 rewrite literal_word_endpoint by(first[exact Keys|exact Size|lia]).
 destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 destruct(lineLiteralParse key(frontInput m)start)as[payload ending|tag error]eqn:Read;
 cbn[readerEnd];[|intro Run;inversion Run;exact I].
 pose proof(literal_parse_bounds _ _ _ _ _ Keys Read)as[Bound PayloadKind].
 change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 assert(Nonzero:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero.
 rewrite !word_constant_value by lia.
 assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress;
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 pose proof(natspan_literal_payload_words m key start ending payload Keys Size Read)as Value.
 intro Run;injection Run as Flow State;subst q t;unfold NatSpanPayloadPost,NatSpanPayloadState.
 destruct(eqb(W(Z.of_nat(keyCode key)))(W 35));
 cbn[lineLiteralSaved setLocs setLoc heap locals Nat.eqb hd tl].
 all:split;[exact IndexPayload|exact Value].
Qed.
End AguaLFrontNatSpanLineLiteralPayload.
Print Assumptions AguaLFrontNatSpanLineLiteralPayload.natspan_line_literal_payload.
