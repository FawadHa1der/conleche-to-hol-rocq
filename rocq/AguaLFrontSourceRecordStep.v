(** The typed source record transition: real member classification, source
    value validation, source masks and the proved four-slot subPut operation.
    This state omits temporary machine locals without omitting any branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceMemberBounds AguaLFrontSourceSubEnd AguaLFrontSourceRecordMasks.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceMemberBounds AguaLFrontSourceSubEnd AguaLFrontSourceRecordMasks.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordStep.
Inductive RecordStep:=RecordDone: list word->RecordStep |RecordMore:nat->nat->Payload->RecordStep.
Definition recordFieldStep m kind position key value seen o:=
 let bit:=recordBit kind key in
   if bit=?0 then RecordDone subRecordError else
   if negb(Nat.land seen bit=?0)then RecordDone subRecordError else
   let endpoint:=subEnd(frontInput m)position key value in
   if position<?endpoint then RecordMore endpoint(Nat.lor seen bit)
     (subPut m(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))(W(Z.of_nat endpoint))o)
   else RecordDone subRecordError.
Definition recordStep m kind required i want seen o:=match memberView(frontInput m)i want with
 |MemberBad=>RecordDone subRecordError
 |MemberClose position trailing=>
   if trailing&&negb(seen=?0)then RecordDone subRecordError else
   if negb(Nat.land seen required=?required)then RecordDone subRecordError else
   RecordDone(payloadWords(W(Z.of_nat(Datatypes.S position)))o)
 |MemberField position key value=>recordFieldStep m kind position key value seen o end.
Theorem record_more_bounds m kind required i want seen o endpoint seen' next:
 (seen<32)%nat ->recordStep m kind required i want seen o=RecordMore endpoint seen' next ->
 i<endpoint /\ endpoint<=List.length(frontInput m) /\ seen'<32.
Proof.
 intros Seen;unfold recordStep,recordFieldStep;destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - discriminate.
 - destruct(trailing&&negb(seen=?0)),(negb(Nat.land seen required=?required));discriminate.
 - destruct(recordBit kind key=?0),(negb(Nat.land seen(recordBit kind key)=?0));try discriminate.
   destruct(position<?subEnd(frontInput m)position key value)eqn:Progress;[|discriminate].
   intro Step;injection Step as Endpoint Mask Payload;subst endpoint seen' next.
   apply Nat.ltb_lt in Progress;destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Value Bound]].
   pose proof(sub_end_bound(frontInput m)position key value);pose proof(record_seen_bound seen kind key Seen);lia.
Qed.
Theorem record_done_shape m kind required i want seen o values:
 recordStep m kind required i want seen o=RecordDone values ->List.length values=5.
Proof.
 unfold recordStep,recordFieldStep;destruct(memberView(frontInput m)i want)as[|position trailing|position key value];
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 intro Step;try discriminate;inversion Step;reflexivity.
Qed.
End AguaLFrontSourceRecordStep.
Print Assumptions AguaLFrontSourceRecordStep.record_more_bounds.
