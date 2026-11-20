(** Exact source numeric index retained by all three line index branches, with the actual NONE sentinel preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontSourcePayloadNatural AguaLFrontNatSpanLinePayload AguaLFrontReadNatValue ScanCursorObjectReaders
 ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 AguaLFrontSourcePayloadNatural AguaLFrontNatSpanLinePayload AguaLFrontReadNatValue ScanCursorObjectReaders ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineIndexPayload.
Definition natspan_lineIndexKey ik:=match ik with IdxIn=>kIn|IdxIl=>kIl|IdxIe=>kIe end.
Local Opaque word byte U W eqb slotNatValue.
Theorem natspan_line_index_payload readers source m s i want kind index pl position start ik q t:
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers(natspan_lineIndexKey ik)(lineSourceMember s(MemberField position(natspan_lineIndexKey ik)start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField source(frontInput m)position(natspan_lineIndexKey ik)start kind index pl)t.
Proof.
 intros[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size KindBound Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(num_end_bounds(frontInput m)start)as[Low High].
 rewrite Nat.max_r in High by lia.
 assert(Reader:slotNatValue m(W(Z.of_nat position))(W(Z.of_nat start))=
 W(Z.of_nat(numberSlot(frontInput m)position start))).
 { rewrite slot_nat_source by exact Size;rewrite !word_constant_value by lia;rewrite !Nat2Z.id;reflexivity. }
 assert(Number:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start=false ->
 NaturalValue(readNatValue m(W(Z.of_nat start))(W(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)start))))
 (ScanCursorWord.readNatAt(frontInput m)start(ScanCursorNumber.numEnd(frontInput m)start))).
 { intro Nonempty;eapply(natural_payload m position start);[exact Size|lia|].
   unfold ScanCursorObjectReaders.natural;rewrite Nonempty;reflexivity. }
 destruct ik;cbn[natspan_lineIndexKey lineKeyModel lineSourceField Scan.indexKey ScanCursorLineControl.kind];
 unfold lineRecIndexModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Kind,Reader;change(W 0)with(W(Z.of_nat 0));
 rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:destruct(negb(Nat.eqb kind 0));[intro Run;inversion Run;exact I|].
 all:unfold numberSlot;destruct(Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start)eqn:Empty;
 [intro Run;inversion Run;exact I|].
 all:destruct(Nat.ltb position(ScanCursorNumber.numEnd(frontInput m)start))eqn:Progress;
 [|intro Run;inversion Run;exact I].
 all:rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)0=false)by(apply Nat.eqb_neq;apply Nat.ltb_lt in Progress;lia).
 all:rewrite Nonzero;intro Run;inversion Run;subst q t;
 unfold NatSpanPayloadPost,NatSpanPayloadState;cbn[lineIndexKind setLoc heap locals Nat.eqb];
 split;[apply Number;reflexivity|exact PayloadValue].
Qed.
End AguaLFrontNatSpanLineIndexPayload.
Print Assumptions AguaLFrontNatSpanLineIndexPayload.natspan_line_index_payload.
