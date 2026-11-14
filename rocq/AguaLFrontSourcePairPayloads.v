(** The same two live numeric slots describe binder records and numeric
    names. Validation-only fields remain checked but do not alter denotation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural AguaLFrontSourceApplicationPayload
 AguaLFrontSourceRecordSchemas ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders
 ScanCursorBinderInfo ScanCursorLamExpr ScanCursorForallExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural AguaLFrontSourceApplicationPayload
 AguaLFrontSourceRecordSchemas ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePairPayloads.
Theorem binder_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads ScanCursorLamExpr.fields m AppPayload.
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorLamExpr.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros position index state o endpoint next Before Related Read Progress;
  unfold ScanCursorObjectReaders.slotDrop in Read;cbn[read slotOf]in Read.
 - destruct(ScanCursorBinderInfo.result(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint;exact Related.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(payload0 o)(snd state)/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value).
   split;[exact(proj1 Related)|eapply natural_payload;eassumption].
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint;exact Related.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload1 o)(fst state)).
   split;[eapply natural_payload;eassumption|exact(proj2 Related)].
Qed.
Theorem forall_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads ScanCursorForallExpr.fields m AppPayload.
Proof. apply binder_payloads. Qed.
Theorem numeric_name_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads numFields m AppPayload.
Proof.
 intro Size;intros key slot Field;destruct key;cbn[numFields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros position index state o endpoint next Before Related Read Progress;
  cbn[read slotOf]in Read;
  destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
  cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
 - change(NaturalValue(payload0 o)(snd state)/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value).
   split;[exact(proj1 Related)|eapply natural_payload;eassumption].
 - change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload1 o)(fst state)).
   split;[eapply natural_payload;eassumption|exact(proj2 Related)].
Qed.
End AguaLFrontSourcePairPayloads.
Print Assumptions AguaLFrontSourcePairPayloads.binder_payloads.
Print Assumptions AguaLFrontSourcePairPayloads.numeric_name_payloads.
