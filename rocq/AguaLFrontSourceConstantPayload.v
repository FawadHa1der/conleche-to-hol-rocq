(** Constant-list pointers are justified by the actual us field observation,
    and required-bit completion will establish that observation occurred. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorConstExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceConstantPayload.
Definition ListPointer m pointer values:=exists ending,
 ScanCursorNatList.scanNatList(frontInput m)(Z.to_nat(U pointer))=Success values ending.
Definition ConstPayload m seen o(st:nat*list nat):=NaturalValue(payload3 o)(fst st)/\
 (Nat.land seen 2=2%nat ->ListPointer m(payload1 o)(snd st)).
Lemma initial m:ConstPayload m 0 emptyPayload(0%nat,[]).
Proof. split;[apply zero_value|intro Impossible;discriminate]. Qed.
Theorem constant_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SeenSlotPayloads ScanCursorConstExpr.fields m(ConstPayload m).
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorConstExpr.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros seen position index state o endpoint next Before Related Read Progress;
  cbn[read slotOf]in Read.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\
    (Nat.land(Nat.lor seen 1)2=2%nat ->ListPointer m(payload1 o)(snd state))).
   split;[eapply natural_payload;eassumption|rewrite one_preserves_two;exact(proj2 Related)].
 - destruct(ScanCursorNatList.scanNatList(frontInput m)index)as[values ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(payload3 o)(fst state)/\
    (Nat.land(Nat.lor seen 2)2=2%nat ->ListPointer m(W(Z.of_nat index))values)).
   split;[exact(proj1 Related)|intro Seen].
   destruct(natural_list_bounds _ _ _ _ Reader)as[Low High].
   assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
   exists ending;rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Reader.
Qed.
End AguaLFrontSourceConstantPayload.
Print Assumptions AguaLFrontSourceConstantPayload.constant_payloads.
