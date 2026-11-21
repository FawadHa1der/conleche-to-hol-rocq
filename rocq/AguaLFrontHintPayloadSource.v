(** Actual hint words denote the exact source hint constructor. The
    regular height uses the same sentinel-aware natural interpretation as
    other original numeric payloads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontUtf8CharModel AguaLFrontHintPayloadCode AguaLFrontHintSourceShape
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontNumEndCode AguaLFrontReadNatValue
 AguaLFrontSourceSkip AguaLFrontSourceKeyEnd AguaLFrontSourceValueAt AguaLFrontSourceNumEnd AguaLFrontSourcePayloadNatural
 Scan ScanTypes ScanCursor ScanCursorKey ScanCursorValue ScanCursorNumber ScanCursorResult ScanCursorObjectReaders ScanCursorHints.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontUtf8CharModel AguaLFrontHintPayloadCode AguaLFrontHintSourceShape
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontNumEndCode AguaLFrontReadNatValue
 AguaLFrontSourceSkip AguaLFrontSourceKeyEnd AguaLFrontSourceValueAt AguaLFrontSourceNumEnd AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintPayloadSource.
Local Opaque word byte U W B UB add eqb readNatValue.
Lemma hint_next i:add(W(Z.of_nat i))(W 1)=W(Z.of_nat(i+1)).
Proof. rewrite add_word_constants;f_equal;lia. Qed.
Lemma hint_input_byte m i:Z.of_nat i<wordModulus->
 utf8InputByte m(W(Z.of_nat i))=W(Z.of_nat(ScanCursor.byteAt(frontInput m)i)).
Proof.
 intro Bound;unfold utf8InputByte;rewrite word_constant_value by lia;f_equal.
 unfold ScanCursor.byteAt;symmetry;apply front_input_nth.
Qed.
Lemma hint_quoted m i first:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanCursor.byteAt(frontInput m)i=34%nat->ScanCursor.byteAt(frontInput m)(i+1)=first->
 (i+1<List.length(frontInput m))%nat->
 hintPayloadValue m(W(Z.of_nat i))=
 if eqb(W(Z.of_nat first))(W 97)then[W 1;W 0]else[W 2;W 0].
Proof.
 intros Size Quote First Inside.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 unfold hintPayloadValue;rewrite input_length_word by lia;rewrite word_constant_value by lia.
 assert(Outside:(Z.of_nat(List.length(AguaL.bytes m 243))<=?Z.of_nat i)=false)by(apply Z.leb_gt;lia).
 rewrite Outside,hint_input_byte,Quote by lia;change(eqb(W(Z.of_nat 34))(W 34))with true.
 rewrite hint_next,word_constant_value,hint_input_byte,First by lia.
 assert(Next:(Z.of_nat(i+1)<?Z.of_nat(List.length(AguaL.bytes m 243)))=true)by(apply Z.ltb_lt;lia).
 rewrite Next;reflexivity.
Qed.
Lemma hint_regular m i number:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 HintSourceShape(frontInput m)i(HRRegular number)->
 exists value,hintPayloadValue m(W(Z.of_nat i))=[W 3;value]/\NaturalValue value number.
Proof.
 intros Size Shape;unfold HintSourceShape in Shape.
 set(b:=frontInput m)in *;set(p:=ScanCursor.skipWs b(i+1))in *;
 set(ke:=ScanCursorKey.keyEnd b(p+1))in *;set(v:=ScanCursorValue.valueAt b p ke)in *;
 set(e:=ScanCursorNumber.numEnd b v)in *.
 destruct Shape as[Brace[Key[Value Number]]].
 assert(Length:List.length b=List.length(AguaL.bytes m 243))by(unfold b,frontInput;apply length_map).
 destruct(ScanCursorKey.keyEnd_bounds b(p+1)Key)as[KeyLow KeyHigh];fold ke in KeyLow,KeyHigh.
 pose proof(proj1(ScanCursor.skip_bounds Scan.isWs b(i+1)))as Prefix;change(i+1<=p)%nat in Prefix.
 destruct(ScanCursorValue.bounds b p ke ltac:(lia)KeyHigh Value)as[ValueLow ValueHigh].
 fold v in ValueLow,ValueHigh.
 exists(readNatValue m(W(Z.of_nat v))(W(Z.of_nat e)));split.
 2:{ eapply natural_payload;[lia|exact ValueLow|exact Number]. }
 unfold hintPayloadValue;rewrite input_length_word by lia;rewrite word_constant_value by lia.
 assert(Outside:(Z.of_nat(List.length(AguaL.bytes m 243))<=?Z.of_nat i)=false)by(apply Z.leb_gt;lia).
 rewrite Outside,hint_input_byte by lia;fold b;rewrite Brace;change(eqb(W(Z.of_nat 123))(W 34))with false;cbn beta iota zeta.
 rewrite hint_next;unfold whitespaceClasses;rewrite skip_source by lia.
 rewrite word_constant_value by lia;rewrite Nat2Z.id;change whitespaceByte with Scan.isWs;fold b;change(ScanCursor.skip Scan.isWs b(i+1))with p.
 rewrite hint_next.
 rewrite word_constant_value by lia.
 assert(PrefixInside:(Z.of_nat(List.length(AguaL.bytes m 243))<=?Z.of_nat(p+1))=false)by(apply Z.leb_gt;lia).
 rewrite PrefixInside;rewrite key_end_source by lia;rewrite(word_constant_value(Z.of_nat(p+1)))by lia;rewrite Nat2Z.id;fold b ke.
 rewrite word_constant_value by lia.
 assert(KeyInside:(Z.of_nat(List.length(AguaL.bytes m 243))<=?Z.of_nat ke)=false)by(apply Z.leb_gt;lia).
 rewrite KeyInside;rewrite value_at_source by(rewrite ?word_constant_value by lia;lia).
 rewrite !word_constant_value by lia;rewrite !Nat2Z.id;fold b v.
 rewrite num_end_source by lia;rewrite word_constant_value by lia;rewrite Nat2Z.id;fold b e;reflexivity.
Qed.
Definition HintPayload values hints:=match hints with
 |HRAbbrev=>values=[W 1;W 0]|HROpaque=>values=[W 2;W 0]
 |HRRegular n=>exists height,values=[W 3;height]/\NaturalValue height n end.
Lemma hint_payload_slots values hints:
 HintPayload values hints->HintPayload[hd(W 0)values;hd(W 0)(tl values)]hints.
Proof.
 destruct hints;cbn[HintPayload];intro Related.
 - rewrite Related;reflexivity.
 - rewrite Related;reflexivity.
 - destruct Related as[height[Values Number]];rewrite Values;exists height;auto.
Qed.
Lemma hint_payload_initial:HintPayload[W 3;W 0](HRRegular 0).
Proof. exists(W 0);split;[reflexivity|apply zero_value]. Qed.
Theorem hint_payload_source m i hints ending:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanCursorHints.scanHints(frontInput m)i=Success hints ending->
 HintPayload(hintPayloadValue m(W(Z.of_nat i)))hints.
Proof.
 intros Size Read;pose proof(hints_source_shape _ _ _ _ Read)as Shape;destruct hints.
 - destruct Shape as[Quote[First Inside]];unfold HintPayload;rewrite(hint_quoted m i 97 Size Quote First Inside);reflexivity.
 - destruct Shape as[Quote[First Inside]];unfold HintPayload;rewrite(hint_quoted m i 111 Size Quote First Inside);reflexivity.
 - apply hint_regular;assumption.
Qed.
End AguaLFrontHintPayloadSource.
Print Assumptions AguaLFrontHintPayloadSource.hint_payload_source.
