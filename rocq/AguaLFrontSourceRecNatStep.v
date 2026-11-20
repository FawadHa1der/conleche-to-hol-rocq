(** Physical rec_nat_list branches at a source cursor. The payload reader's
    permissive separators are preserved; later successful-list refinement
    establishes that every visited separator is source-valid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontRecNatCode AguaLFrontRecNatBody AguaLFrontRecNatNumber AguaLFrontReadNatValue
 AguaLFrontSourceRecNatState AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords
 AguaLFrontSourceNumEnd Scan ScanCursor ScanCursorNumber ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontRecNatCode AguaLFrontRecNatBody AguaLFrontRecNatNumber AguaLFrontReadNatValue
 AguaLFrontSourceRecNatState AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords AguaLFrontSourceNumEnd.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecNatStep.
Local Opaque word byte U W UB B add eqb readNatValue recNatNumberModel.
Theorem rec_body_source m i s:
 heap s=m->locals s 0%nat=W(Z.of_nat i)->
 Z.of_nat(List.length(bytes m 243))<wordModulus->(i<List.length(frontInput m))%nat->
 recNatBodyModel s=
 let ready:=setLoc s 4(W(Z.of_nat(ScanCursor.byteAt(frontInput m)i)))in
 if Nat.eqb(ScanCursor.byteAt(frontInput m)i)93 then
 (Returned[W(Z.of_nat(Datatypes.S i));locals s 2%nat;locals s 3%nat],ready)else
 if Scan.isDigit(ScanCursor.byteAt(frontInput m)i)then recNatNumberModel ready else
 (Normal,setLoc ready 0(W(Z.of_nat(Datatypes.S i)))).
Proof.
 intros Heap Cursor Size Inside.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold recNatBodyModel;rewrite Heap,Cursor,input_length_word by exact Size.
 rewrite word_constant_value by lia.
 assert(Test:(Z.of_nat(List.length(bytes m 243))<=?Z.of_nat i)=false)by(apply Z.leb_gt;lia).
 rewrite Test,<-front_input_nth;fold(ScanCursor.byteAt(frontInput m)i).
 change(W 93)with(W(Z.of_nat 93));rewrite natural_words_eq by(first[apply natural_byte_bound|unfold wordModulus;lia]).
 rewrite natural_increment;destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)93);[reflexivity|].
 rewrite(word_constant_value(Z.of_nat(ScanCursor.byteAt(frontInput m)i)))by(pose proof(natural_byte_bound m i);lia).
 change(U(W 48))with(Z.of_nat 48);change(U(W 57))with(Z.of_nat 57);rewrite !natural_leb;reflexivity.
Qed.
Local Transparent recNatNumberModel.
Theorem rec_number_source m i s:
 heap s=m->locals s 0%nat=W(Z.of_nat i)->
 Z.of_nat(List.length(bytes m 243))<wordModulus->(i<List.length(frontInput m))%nat->
 ScanCursorNumber.numEnd(frontInput m)i<>i->
 recNatNumberModel s=(Normal,recNatSaved(setLoc(setLoc s 5(W(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)i))))
 6(readNatValue m(W(Z.of_nat i))(W(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)i)))))).
Proof.
 intros Heap Cursor Size Inside Nonempty.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(ScanCursorNatList.number_bounds _ _ Inside Nonempty)as Bounds.
 unfold recNatNumberModel;rewrite Heap,Cursor,num_end_source by exact Size.
 rewrite(word_constant_value(Z.of_nat i))by lia;rewrite Nat2Z.id.
 rewrite word_constant_value by lia.
 assert(Test:(Z.of_nat(ScanCursorNumber.numEnd(frontInput m)i)<=?Z.of_nat i)=false)by(apply Z.leb_gt;lia).
 rewrite Test;reflexivity.
Qed.
Lemma whitespace_not_digit c:Scan.isWs c=true->Nat.eqb c 93=false /\ Scan.isDigit c=false.
Proof.
 unfold Scan.isWs;intro Ws;apply orb_true_iff in Ws as[Ws|Ws].
 - apply orb_true_iff in Ws as[Ws|Ws];apply Nat.eqb_eq in Ws;subst c;split;reflexivity.
 - apply Nat.eqb_eq in Ws;subst c;split;reflexivity.
Qed.
End AguaLFrontSourceRecNatStep.
Print Assumptions AguaLFrontSourceRecNatStep.rec_body_source.
Print Assumptions AguaLFrontSourceRecNatStep.rec_number_source.
