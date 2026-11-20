(** Exact source natural payload retained by bvar, sort, succ and param, with the actual NONE sentinel preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords
 AguaLFrontSourcePayloadNatural AguaLFrontNatSpanLinePayload AguaLFrontReadNatValue
 ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorObject ScanCursorObjectReaders ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords
 AguaLFrontSourcePayloadNatural AguaLFrontNatSpanLinePayload AguaLFrontReadNatValue ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineScalarPayload.
Lemma natspan_line_payload_zero pl:eqb(W(Z.of_nat(linePayloadKind pl)))(W 0)=isAbsent pl.
Proof. destruct pl;reflexivity. Qed.
Local Opaque word byte U W eqb slotNatValue.
Theorem natspan_line_scalar_payload readers m s i want kind index pl position start key q t:
 (key=kBvar\/key=kSort\/key=kSucc\/key=kParam)->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros Keys[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(num_end_bounds(frontInput m)start)as[Low High];rewrite Nat.max_r in High by lia.
 assert(Reader:slotNatValue m(W(Z.of_nat position))(W(Z.of_nat start))=
 W(Z.of_nat(numberSlot(frontInput m)position start))).
 { rewrite slot_nat_source by exact Size;rewrite !word_constant_value by lia;rewrite !Nat2Z.id;reflexivity. }
 assert(Number:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start=false ->
 NaturalValue(readNatValue m(W(Z.of_nat start))(W(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)start))))
 (ScanCursorWord.readNatAt(frontInput m)start(ScanCursorNumber.numEnd(frontInput m)start))).
 { intro Nonempty;eapply(natural_payload m position start);[exact Size|lia|].
   unfold ScanCursorObjectReaders.natural;rewrite Nonempty;reflexivity. }
 destruct Keys as[Key|[Key|[Key|Key]]];subst key;
 cbn[lineKeyModel lineSourceField Scan.indexKey ScanCursorPayload.readers];
 unfold lineRecScalarModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,Reader,natspan_line_payload_zero.
 all:destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 all:unfold numberSlot,ScanCursorObjectReaders.natural;
 destruct(Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start)eqn:Empty;
 [intro Run;inversion Run;exact I|];cbn[ScanCursorObject.mapResult].
 all:destruct(Nat.ltb position(ScanCursorNumber.numEnd(frontInput m)start))eqn:Progress;
 [|intro Run;inversion Run;exact I].
 all:change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)0=false)by(apply Nat.eqb_neq;apply Nat.ltb_lt in Progress;lia).
 all:rewrite Nonzero;intro Run;inversion Run;subst q t;
 unfold NatSpanPayloadPost,NatSpanPayloadState;cbn[lineScalarSaved lineScalarExpr lineScalarLevel setLoc heap locals Nat.eqb keyCode];
 split;[exact IndexPayload|];cbn[NatSpanPayloadWords];split;[reflexivity|apply Number;reflexivity].
Qed.
End AguaLFrontNatSpanLineScalarPayload.
Print Assumptions AguaLFrontNatSpanLineScalarPayload.natspan_line_scalar_payload.
