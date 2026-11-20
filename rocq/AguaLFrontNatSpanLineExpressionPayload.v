(** Every actual expression-record line branch retains its exact typed source payload layout, including constant list provenance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecExpression AguaLFrontLineRecDispatch AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineRecordReaders AguaLFrontSourceLineName AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontSourceLineRecordPayload AguaLFrontSourceLineRecordShape AguaLFrontNatSpanLinePayload AguaLFrontSourcePayloadNatural
 ScanTypes Scan ScanCursorResult ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecExpression AguaLFrontLineRecDispatch AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineRecordReaders AguaLFrontSourceLineName AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontSourceLineRecordPayload AguaLFrontSourceLineRecordShape AguaLFrontNatSpanLinePayload AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineExpressionPayload.
Lemma natspan_line_expression_required key:(key=kApp\/key=kLam\/key=kForallE\/key=kLetE\/key=kConst\/key=kProj)->
 lineExprRequired(W(Z.of_nat(keyCode key)))=W(Z.of_nat(recordMask key)).
Proof. intros Keys;destruct Keys as[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;reflexivity. Qed.
Lemma natspan_expression_saved_payload m key pl index s:
 (key=kApp\/key=kLam\/key=kForallE\/key=kLetE\/key=kConst\/key=kProj)->
 RecordShape key pl->locals s 11%nat=W(Z.of_nat(keyCode key))->
 NaturalValue(locals s 5%nat)index->
 RecordPayloadWords m pl(locals s 15%nat)(locals s 16%nat)(locals s 17%nat)(locals s 18%nat)->
 NatSpanPayloadState m index pl(lineExprSaved s).
Proof.
 intros Keys Shape Key Index Related;destruct Keys as[Eq|[Eq|[Eq|[Eq|[Eq|Eq]]]]];subst key;
 unfold NatSpanPayloadState,lineExprSaved,lineExprTag;rewrite Key;cbn[keyCode setLoc locals Nat.eqb].
 all:split;[exact Index|].
 all:destruct pl as[|name|level|expr|decl|];cbn[RecordShape]in Shape;try contradiction.
 all:destruct expr;cbn[RecordShape]in Shape;try contradiction;
 cbn[NatSpanPayloadWords RecordPayloadWords]in Related|-*;tauto.
Qed.
Local Opaque word byte U W eqb recordValue lineRecordParse.
Theorem natspan_line_expression_payload readers m s i want kind index pl position start key q t:
 lineRecordReader readers=recordValue->(key=kApp\/key=kLam\/key=kForallE\/key=kLetE\/key=kConst\/key=kProj)->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros RecordReader Keys[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Record:RecordKind key)by(destruct Keys as[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;exact I).
 rewrite line_record_field_shape by exact Record.
 pose proof(natspan_line_expression_required key Keys)as Required.
 pose proof(line_record_value_endpoint m key start Record Size ltac:(lia))as Endpoint.
 destruct Keys as[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;cbn[lineKeyModel];
 unfold lineRecExprModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero,RecordReader,Required,Endpoint.
 all:destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 all:match type of Endpoint with context[lineRecordParse ?key ?input ?start]=>
 destruct(lineRecordParse key input start)as[payload ending|tag error]eqn:Read end;
 cbn[readerEnd];[|intro Run;inversion Run;exact I].
 all:pose proof(line_record_shape _ _ _ _ _ Record Read)as Shape;
 destruct(line_record_value_payload m _ start _ _ Record Size ltac:(lia)Read)as[a[b[c[d[Words Related]]]]];
 rewrite Words;cbn[hd tl].
 all:pose proof(line_record_bounds _ _ _ _ _ Record Read)as[Bound PayloadKind];cbn[lineRecordKind]in PayloadKind.
 all:change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero;
 cbn[setLoc locals Nat.eqb];rewrite !word_constant_value by lia.
 all:assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress;
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 all:intro Run;injection Run as Flow State;subst q t;unfold NatSpanPayloadPost;
 match type of Shape with RecordShape ?k _=>apply natspan_expression_saved_payload with(key:=k)end;
 cbn[setLocs setLoc heap locals Nat.eqb hd tl];
 first[exact Shape|reflexivity|exact IndexPayload|exact Related|intuition congruence].
Qed.
End AguaLFrontNatSpanLineExpressionPayload.
Print Assumptions AguaLFrontNatSpanLineExpressionPayload.natspan_line_expression_payload.
