(** Exact literal-field source control and endpoint after actual quoted/string
    scanning. The emitted numeric word and raw string span remain computed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecLiteral AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineLiteralReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecLiteral AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineLiteralReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineLiteral.
Local Opaque word byte U W eqb quotedNatValue sourceScanString lineLiteralParse.
Theorem line_literal_source readers m s i want kind index pl position start key q t:
 lineQuotedReader readers=quotedNatValue->lineStringReader readers=sourceScanString->LineLiteralKey key->
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 LineFieldPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)q t.
Proof.
 intros Quoted String Keys[Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Model:forall ready,lineKeyModel readers key ready=
 lineRecLiteralModel(lineQuotedReader readers)(lineStringReader readers)ready)
 by(intro ready;destruct Keys as[Key|Key];subst key;reflexivity).
 rewrite Model,line_literal_field_shape by exact Keys;unfold lineRecLiteralModel;
 cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero,Quoted,String;fold(literalWordEnd m key start).
 rewrite literal_word_endpoint by(first[exact Keys|exact Size|lia]).
 destruct(negb(isAbsent pl));[intro Run;inversion Run;reflexivity|].
 destruct(lineLiteralParse key(frontInput m)start)as[payload ending|tag error]eqn:Read;
 cbn[readerEnd];[|intro Run;inversion Run;reflexivity].
 pose proof(literal_parse_bounds _ _ _ _ _ Keys Read)as[Bound PayloadKind].
 change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 assert(Nonzero:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero.
 rewrite !word_constant_value by lia.
 assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress;
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 intro Run;inversion Run;subst q t;split;[reflexivity|].
 destruct(eqb(W(Z.of_nat(keyCode key)))(W 35));constructor;
 cbn[lineLiteralSaved setLocs setLoc heap locals Nat.eqb hd tl];try reflexivity;try assumption;rewrite PayloadKind;reflexivity.
Qed.
End AguaLFrontSourceLineLiteral.
Print Assumptions AguaLFrontSourceLineLiteral.line_literal_source.
