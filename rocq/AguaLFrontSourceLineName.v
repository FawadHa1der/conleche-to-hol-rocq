(** Exact name-record line branch control and typed source endpoint/kind.
    Every record parse is the concrete source parser, including its errors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecStructured AguaLFrontLineRecDispatch AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineRecordReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes Scan ScanCursorResult ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecStructured AguaLFrontLineRecDispatch AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineRecordReaders AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineName.
Lemma line_record_field_shape b position key start kind index pl:RecordKind key->
 lineSourceField ScanCursorPayload.readers b position key start kind index pl=
 if negb(isAbsent pl)then LineSourceDone else
 match lineRecordParse key b start with
 |Failure _ _=>LineSourceDone
 |Success payload endpoint=>if Nat.ltb position endpoint then LineSourceMore endpoint kind index payload else LineSourceDone end.
Proof. destruct key;cbn[RecordKind];intro Kind;try contradiction;reflexivity. Qed.
Local Opaque word byte U W eqb recordValue lineRecordParse.
Theorem line_name_source readers m s i want kind index pl position start key q t:
 lineRecordReader readers=recordValue->(key=kStr\/key=kNum)->
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 LineFieldPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)q t.
Proof.
 intros RecordReader Keys[Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Record:RecordKind key)by(destruct Keys as[Key|Key];subst key;exact I).
 rewrite line_record_field_shape by exact Record.
 pose proof(line_record_value_endpoint m key start Record Size ltac:(lia))as Endpoint.
 destruct Keys as[Key|Key];subst key;cbn[lineKeyModel];
 unfold lineRecNameModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero,RecordReader;
 cbn[keyCode recordMask]in Endpoint|-*;change(W(Z.of_nat 3))with(W 3)in Endpoint;rewrite Endpoint.
 all:destruct(negb(isAbsent pl));[intro Run;inversion Run;reflexivity|].
 all:match type of Endpoint with context[lineRecordParse ?key ?input ?start]=>
 destruct(lineRecordParse key input start)as[payload ending|tag error]eqn:Read end;
 cbn[readerEnd];[|intro Run;inversion Run;reflexivity].
 all:pose proof(line_record_bounds _ _ _ _ _ Record Read)as[Bound PayloadKind];cbn[lineRecordKind]in PayloadKind.
 all:change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero;
 cbn[setLoc locals Nat.eqb];rewrite !word_constant_value by lia.
 all:assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress;
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 all:intro Run;inversion Run;subst q t;split;[reflexivity|constructor];
 cbn[lineNameSaved setLocs setLoc heap locals Nat.eqb hd tl keyCode];try reflexivity;try assumption;rewrite PayloadKind;reflexivity.
Qed.
End AguaLFrontSourceLineName.
Print Assumptions AguaLFrontSourceLineName.line_name_source.
