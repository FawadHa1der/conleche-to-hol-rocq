(** Exact source control and endpoint for bvar, sort, succ and param fields.
    The source payload is parsed in full; machine numeric-word equality is
    intentionally separate because the staged reader has a long-number sentinel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords
 ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorObject ScanCursorObjectReaders ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineScalar.
Lemma line_payload_zero pl:eqb(W(Z.of_nat(linePayloadKind pl)))(W 0)=isAbsent pl.
Proof. destruct pl;reflexivity. Qed.
Local Opaque word byte U W eqb slotNatValue.
Theorem line_scalar_source readers m s i want kind index pl position start key q t:
 (key=kBvar\/key=kSort\/key=kSucc\/key=kParam)->
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers key(lineSourceMember s(MemberField position key start))=(q,t)->
 LineFieldPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)q t.
Proof.
 intros Keys[Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(num_end_bounds(frontInput m)start)as[Low High];rewrite Nat.max_r in High by lia.
 assert(Reader:slotNatValue m(W(Z.of_nat position))(W(Z.of_nat start))=
 W(Z.of_nat(numberSlot(frontInput m)position start))).
 { rewrite slot_nat_source by exact Size;rewrite !word_constant_value by lia;rewrite !Nat2Z.id;reflexivity. }
 destruct Keys as[Key|[Key|[Key|Key]]];subst key;
 cbn[lineKeyModel lineSourceField Scan.indexKey ScanCursorPayload.readers];
 unfold lineRecScalarModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,Reader,line_payload_zero.
 all:destruct(negb(isAbsent pl));[intro Run;inversion Run;reflexivity|].
 all:unfold numberSlot,ScanCursorObjectReaders.natural;
 destruct(Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start)eqn:Empty;
 [intro Run;inversion Run;reflexivity|];cbn[ScanCursorObject.mapResult].
 all:destruct(Nat.ltb position(ScanCursorNumber.numEnd(frontInput m)start))eqn:Progress;
 [|intro Run;inversion Run;reflexivity].
 all:change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)0=false)by(apply Nat.eqb_neq;apply Nat.ltb_lt in Progress;lia).
 all:rewrite Nonzero;intro Run;inversion Run;subst q t;split;[reflexivity|constructor];
 cbn[lineScalarSaved lineScalarExpr lineScalarLevel setLoc heap locals Nat.eqb keyCode];try reflexivity;assumption.
Qed.
End AguaLFrontSourceLineScalar.
Print Assumptions AguaLFrontSourceLineScalar.line_scalar_source.
