(** The str payload's two stored words delimit the source string read at
    the actual value position. Presence is tracked through the real bit mask. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanFastString ScanCursorStrName.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringPayload.
Definition StringSpan m first last text:=exists index ending,
 first=add(W(Z.of_nat index))(W 1)/\last=sub(W(Z.of_nat ending))(W 1)/\
 ScanFastString.scanString(frontInput m)index=Success text ending.
Definition StrPayload m seen o(st:nat*Bytes):=NaturalValue(payload0 o)(fst st)/\
 (Nat.land seen 2=2%nat ->StringSpan m(payload1 o)(payload2 o)(snd st)).
Lemma initial m:StrPayload m 0 emptyPayload(0%nat,[]).
Proof. split;[apply zero_value|intro Impossible;discriminate]. Qed.
Theorem string_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SeenSlotPayloads ScanCursorStrName.fields m(StrPayload m).
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorStrName.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros seen position index state o endpoint next Before Related Read Progress;
  cbn[read slotOf]in Read.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\
    (Nat.land(Nat.lor seen 1)2=2%nat ->StringSpan m(payload1 o)(payload2 o)(snd state))).
   split;[eapply natural_payload;eassumption|rewrite one_preserves_two;exact(proj2 Related)].
 - destruct(ScanFastString.scanString(frontInput m)index)as[text ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(payload0 o)(fst state)/\
    (Nat.land(Nat.lor seen 2)2=2%nat ->StringSpan m(add(W(Z.of_nat index))(W 1))(sub(W(Z.of_nat ending))(W 1))text)).
   split;[exact(proj1 Related)|intro Seen;exists index,ending;repeat split;assumption||reflexivity].
Qed.
End AguaLFrontSourceStringPayload.
Print Assumptions AguaLFrontSourceStringPayload.string_payloads.
