(** Exact source transition for the three line index keys. This theorem
    connects control and endpoint on every input; the separately computed
    machine numeric payload retains its explicit sentinel semantics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontLineRecCode AguaLFrontLineRecNumeric AguaLFrontKeyOracle AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch
 AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineIndex.
Definition lineIndexKey ik:=match ik with IdxIn=>kIn|IdxIl=>kIl|IdxIe=>kIe end.
Local Opaque word byte U W eqb slotNatValue.
Theorem line_index_source readers source m s i want kind index pl position start ik q t:
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers(lineIndexKey ik)(lineSourceMember s(MemberField position(lineIndexKey ik)start))=(q,t)->
 LineFieldPost m(lineSourceField source(frontInput m)position(lineIndexKey ik)start kind index pl)q t.
Proof.
 intros[Heap Cursor Want Kind Payload]Size KindBound Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(num_end_bounds(frontInput m)start)as[Low High].
 rewrite Nat.max_r in High by lia.
 assert(Reader:slotNatValue m(W(Z.of_nat position))(W(Z.of_nat start))=
 W(Z.of_nat(numberSlot(frontInput m)position start))).
 { rewrite slot_nat_source by exact Size;rewrite !word_constant_value by lia;rewrite !Nat2Z.id;reflexivity. }
 destruct ik;cbn[lineIndexKey lineKeyModel lineSourceField Scan.indexKey ScanCursorLineControl.kind];
 unfold lineRecIndexModel;cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Kind,Reader;change(W 0)with(W(Z.of_nat 0));
 rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:destruct(negb(Nat.eqb kind 0));[intro Run;inversion Run;reflexivity|].
 all:unfold numberSlot;destruct(Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)start)eqn:Empty;
 [intro Run;inversion Run;reflexivity|].
 all:destruct(Nat.ltb position(ScanCursorNumber.numEnd(frontInput m)start))eqn:Progress;
 [|intro Run;inversion Run;reflexivity].
 all:rewrite natural_words_eq by(unfold wordModulus in *;lia).
 all:assert(Nonzero:Nat.eqb(ScanCursorNumber.numEnd(frontInput m)start)0=false)by(apply Nat.eqb_neq;apply Nat.ltb_lt in Progress;lia).
 all:rewrite Nonzero;intro Run;inversion Run;subst q t;split;[reflexivity|constructor];
 cbn[lineIndexKind setLoc heap locals Nat.eqb];try reflexivity;assumption.
Qed.
End AguaLFrontSourceLineIndex.
Print Assumptions AguaLFrontSourceLineIndex.line_index_source.
