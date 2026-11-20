(** Declaration validation preserves the index word. The typed declaration is re-parsed separately by apply_dline. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineDeclReaders AguaLFrontNatSpanLinePayload AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontQuotedNatCode
 AguaLFrontSourceScanStringReadout AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontSourceLineDeclReaders AguaLFrontNatSpanLinePayload AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineDeclarationPayload.
Local Opaque word byte U W eqb lineDeclarationValue lineDeclParse.
Theorem natspan_line_declaration_payload readers m s i want kind index pl position start key q t:
 lineDeclReader readers=lineDeclarationValue->LineDeclarationKey key->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros Declaration Keys[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 assert(Model:forall ready,lineKeyModel readers key ready=
 lineRecDeclModel(lineDeclReader readers)ready)
 by(intro ready;destruct Keys as[Key|[Key|[Key|[Key|[Key|Key]]]]];subst key;reflexivity).
 rewrite Model,line_declaration_field_shape by exact Keys;unfold lineRecDeclModel;
 cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero,Declaration.
 rewrite line_declaration_endpoint by(first[exact Keys|exact Size|lia]).
 destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 destruct(lineDeclParse key(frontInput m)start)as[payload ending|tag error]eqn:Read;
 cbn[readerEnd];[|intro Run;inversion Run;exact I].
 pose proof(declaration_parse_bounds _ _ _ _ _ Keys Read)as[Bound PayloadKind].
 change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 assert(Nonzero:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero.
 rewrite !word_constant_value by lia.
 assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress;
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 intro Run;injection Run as Flow State;subst q t;unfold NatSpanPayloadPost,NatSpanPayloadState;
 cbn[setLocs setLoc heap locals Nat.eqb hd tl];split;[exact IndexPayload|].
 destruct payload;cbn[linePayloadKind]in PayloadKind;try discriminate;exact I.
Qed.
End AguaLFrontNatSpanLineDeclarationPayload.
Print Assumptions AguaLFrontNatSpanLineDeclarationPayload.natspan_line_declaration_payload.
