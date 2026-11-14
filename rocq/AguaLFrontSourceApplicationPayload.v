(** Application payloads retain the actual word sentinel; when accepted,
    their fn/arg words denote the exact source natural values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorAppExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceApplicationPayload.
Definition AppPayload o(st:nat*nat):=NaturalValue(payload0 o)(snd st)/\NaturalValue(payload1 o)(fst st).
Lemma initial:AppPayload emptyPayload(0%nat,0%nat).
Proof. split;apply zero_value. Qed.
Theorem application_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads ScanCursorAppExpr.fields m AppPayload.
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorAppExpr.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros position index state o endpoint next Before Related Read Progress;
  cbn[read slotOf]in Read;
  destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Number;
  cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
 - change(NaturalValue(payload0 o)(snd state)/\
    NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value).
   split;[exact(proj1 Related)|eapply natural_payload;eassumption].
 - change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\
    NaturalValue(payload1 o)(fst state)).
   split;[eapply natural_payload;eassumption|exact(proj2 Related)].
Qed.
End AguaLFrontSourceApplicationPayload.
Print Assumptions AguaLFrontSourceApplicationPayload.application_payloads.
