(** Exact live-field order for let and projection records, including source
    validation of the let name and nondep fields that do not survive reading. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorLetExpr ScanCursorProjExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontReadNatValue
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceTriplePayloads.
Definition TriplePayload o a b c:=NaturalValue(payload0 o)a /\ NaturalValue(payload1 o)b /\ NaturalValue(payload2 o)c.
Definition LetPayload o(st:nat*nat*nat):=TriplePayload o(snd(fst st))(fst(fst st))(snd st).
Definition ProjPayload o(st:nat*nat*nat):=TriplePayload o(snd st)(snd(fst st))(fst(fst st)).
Lemma let_initial:LetPayload emptyPayload(0%nat,0%nat,0%nat).
Proof. repeat split;apply zero_value. Qed.
Lemma proj_initial:ProjPayload emptyPayload(0%nat,0%nat,0%nat).
Proof. repeat split;apply zero_value. Qed.
Theorem let_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads ScanCursorLetExpr.fields m LetPayload.
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorLetExpr.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros position index[[a b]c]o endpoint next Before Related Read Progress;
  unfold ScanCursorObjectReaders.slotDrop in Read;cbn[read slotOf]in Read.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(payload0 o)b/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload2 o)c).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint;exact Related.
 - destruct(scanBool(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint;exact Related.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload1 o)a/\NaturalValue(payload2 o)c).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
 - destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
   cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
   change(NaturalValue(payload0 o)b/\NaturalValue(payload1 o)a/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
Qed.
Theorem proj_payloads m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 SlotPayloads ScanCursorProjExpr.fields m ProjPayload.
Proof.
 intro Size;intros key slot Field;destruct key;cbn[ScanCursorProjExpr.fields]in Field;try discriminate.
 all:injection Field as Slot;subst slot;intros position index[[a b]c]o endpoint next Before Related Read Progress;
  cbn[read slotOf]in Read;
  destruct(ScanCursorObjectReaders.natural(frontInput m)index)as[value ending|tag errorPosition]eqn:Reader;
  cbn[mapResult]in Read;try discriminate;injection Read as Next End;subst next endpoint.
 - change(NaturalValue(payload0 o)c/\NaturalValue(payload1 o)b/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
 - change(NaturalValue(payload0 o)c/\NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload2 o)a).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
 - change(NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value/\NaturalValue(payload1 o)b/\NaturalValue(payload2 o)a).
   destruct Related as[A[B C]];repeat split;try assumption;eapply natural_payload;eassumption.
Qed.
End AguaLFrontSourceTriplePayloads.
Print Assumptions AguaLFrontSourceTriplePayloads.let_payloads.
Print Assumptions AguaLFrontSourceTriplePayloads.proj_payloads.
