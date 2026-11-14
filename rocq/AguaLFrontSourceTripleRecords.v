(** Complete let/projection records denote the actual source expression
    constructors when their three retained numeric words are not sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas
 AguaLFrontSourceTriplePayloads AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorLetExpr ScanCursorProjExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose
 AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordPayloadRelation
 AguaLFrontSourceObjectPrefix AguaLFrontSourceTriplePayloads AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceTripleRecords.
Theorem let_expression m i endpoint first second third spare:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kLetE 27 i=[endpoint;first;second;third;spare] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->third<>W 18446744073709551615 ->
 exists ending,ScanCursorLetExpr.scanLetExpr(frontInput m)i=
  Success(ERLet(Z.to_nat(U first))(Z.to_nat(U third))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero First Second Third.
 pose proof(source_record_entry_payload ScanCursorLetExpr.fields m kLetE 27 LetPayload i(0%nat,0%nat,0%nat)
  (AguaLFrontSourceRecordSchemas.let_expression m)(let_payloads m Size)let_initial)as Related.
 rewrite Record in Related;rewrite ScanCursorLetExpr.generic.
 destruct(scanObject ScanCursorLetExpr.fields 27(0%nat,0%nat,0%nat)(frontInput m)i)as[[[a b]c]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly PayloadResult]in Related;destruct Related as[o[Values Related]].
   unfold payloadWords in Values;injection Values as Endpoint FirstWord SecondWord ThirdWord Spare.
   exists ending;split;[|exact Endpoint].
   cbn[mapResult ScanCursorLetExpr.finish fst snd];unfold LetPayload,TriplePayload in Related;cbn[fst snd]in Related.
   destruct Related as[A[B C]];rewrite FirstWord in First|-*;rewrite SecondWord in Second|-*;rewrite ThirdWord in Third|-*.
   rewrite(A First),(B Second),(C Third);reflexivity.
 - cbn[successOnly PayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint FirstWord SecondWord ThirdWord Spare;contradiction.
Qed.
Theorem projection m i endpoint first second third spare:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kProj 7 i=[endpoint;first;second;third;spare] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->third<>W 18446744073709551615 ->
 exists ending,ScanCursorProjExpr.scanProjExpr(frontInput m)i=
  Success(ERProj(Z.to_nat(U first))(Z.to_nat(U third))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero First Second Third.
 pose proof(source_record_entry_payload ScanCursorProjExpr.fields m kProj 7 ProjPayload i(0%nat,0%nat,0%nat)
  (AguaLFrontSourceRecordSchemas.projection m)(proj_payloads m Size)proj_initial)as Related.
 rewrite Record in Related;rewrite ScanCursorProjExpr.generic.
 destruct(scanObject ScanCursorProjExpr.fields 7(0%nat,0%nat,0%nat)(frontInput m)i)as[[[a b]c]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly PayloadResult]in Related;destruct Related as[o[Values Related]].
   unfold payloadWords in Values;injection Values as Endpoint FirstWord SecondWord ThirdWord Spare.
   exists ending;split;[|exact Endpoint].
   cbn[mapResult ScanCursorProjExpr.finish fst snd];unfold ProjPayload,TriplePayload in Related;cbn[fst snd]in Related.
   destruct Related as[A[B C]];rewrite FirstWord in First|-*;rewrite SecondWord in Second|-*;rewrite ThirdWord in Third|-*.
   rewrite(A First),(B Second),(C Third);reflexivity.
 - cbn[successOnly PayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint FirstWord SecondWord ThirdWord Spare;contradiction.
Qed.
End AguaLFrontSourceTripleRecords.
Print Assumptions AguaLFrontSourceTripleRecords.let_expression.
Print Assumptions AguaLFrontSourceTripleRecords.projection.
