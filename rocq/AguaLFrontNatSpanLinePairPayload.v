(** Actual max and imax payload words denote the first two values of the separately validated source list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontNatListTotal
 AguaLFrontLineRecCode AguaLFrontLineRecStructured AguaLFrontLineRecDispatch AguaLFrontKeyOracle
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar AguaLFrontSourceLinePairBounds
 AguaLFrontSourceRecNatState AguaLFrontSourceRecNatValue AguaLFrontRecNatInvocation AguaLFrontNatSpanLinePayload
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes Scan ScanCursorResult ScanCursorNatList ScanCursorObject ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontNatListTotal
 AguaLFrontLineRecCode AguaLFrontLineRecStructured AguaLFrontLineRecDispatch AguaLFrontKeyOracle
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar AguaLFrontSourceLinePairBounds
 AguaLFrontSourceRecNatState AguaLFrontSourceRecNatValue AguaLFrontRecNatInvocation AguaLFrontNatSpanLinePayload
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLinePairPayload.
Local Opaque word byte U W eqb natListValue.
Theorem natspan_line_pair_payload readers m s i want kind index pl position start key q t:
 lineListReader readers=natListValue->linePairReader readers=recNatValue->(key=kMax\/key=kImax)->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros ListReader PairReader Keys[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 destruct Keys as[Key|Key];subst key;
 cbn[lineKeyModel lineSourceField Scan.indexKey ScanCursorPayload.readers];
 unfold lineRecPairModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero.
 all:destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 all:rewrite ListReader,nat_list_source by exact Size;
 rewrite word_constant_value by lia;rewrite Nat2Z.id;unfold ScanCursorPayload.levelPair.
 all:destruct(ScanCursorNatList.scanNatList(frontInput m)start)as[values endpoint|tag error]eqn:Read;
 cbn[sourceListWords encodeListWords map setLocs setLoc heap locals hd tl Nat.eqb];
 [|intro Run;inversion Run;exact I].
 all:pose proof(natural_list_bounds _ _ _ _ Read)as[Before Bound];pose proof(natural_list_count _ _ _ _ Read)as Count.
 all:change(W 0)with(W(Z.of_nat 0));change(W 2)with(W(Z.of_nat 2));
 rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb endpoint 0=false)by(apply Nat.eqb_neq;lia);rewrite Nonzero;
 cbn[setLoc locals Nat.eqb];rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:destruct values as[|a[|b[|extra rest]]];cbn[length Nat.eqb negb];
 try(intro Run;inversion Run;exact I).
 all:destruct(rec_nat_value_source m start[a;b]endpoint Size Read)as[first[second[Values Related]]];
 rewrite PairReader,Values;cbn[setLocs setLoc heap locals hd tl Nat.eqb].
 all:rewrite !word_constant_value by lia;
 assert(Progress:(U(W(Z.of_nat endpoint))<=?U(W(Z.of_nat position)))=false)
 by(rewrite !word_constant_value by lia;apply Z.leb_gt;lia).
 all:rewrite !word_constant_value in Progress by lia;rewrite Progress;
 assert(SourceProgress:Nat.ltb position endpoint=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 all:intro Run;injection Run as Flow State;subst q t;unfold NatSpanPayloadPost,NatSpanPayloadState;
 cbn[linePairSaved setLocs setLoc heap locals Nat.eqb hd tl keyCode];split;[exact IndexPayload|].
 all:cbn[NatSpanPayloadWords];split;[reflexivity|exact Related].
Qed.
End AguaLFrontNatSpanLinePairPayload.
Print Assumptions AguaLFrontNatSpanLinePairPayload.natspan_line_pair_payload.
