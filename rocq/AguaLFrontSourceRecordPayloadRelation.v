(** Lift local payload updates through the complete actual record traversal.
    Concrete schemas instantiate the relation and prove each update law. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordMasks AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordLoop AguaLFrontSourceSubEnd AguaLFrontSourceMemberView
 AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix
 AguaLFrontSourceObjectMember AguaLFrontSourceRecordEndpoint ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordMasks AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordLoop AguaLFrontSourceSubEnd AguaLFrontSourceMemberView
 AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix
 AguaLFrontSourceObjectMember AguaLFrontSourceRecordEndpoint ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordPayloadRelation.
Definition SlotPayloads {State}(fields:Key->option(Slot State))m(R:Payload->State->Prop):Prop:=
 forall key slot,fields key=Some slot ->forall position value state o endpoint next,
 position<value ->R o state ->read slot(frontInput m)value state=Success next endpoint ->position<endpoint ->
 R(subPut m(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))(W(Z.of_nat endpoint))o)next.
Definition PayloadResult {State}(R:Payload->State->Prop)values(r:option(State*nat)):Prop:=match r with
 |None=>values=subRecordError
 |Some(state,endpoint)=>exists o,values=payloadWords(W(Z.of_nat endpoint))o /\ R o state end.
Theorem source_record_fuel_payload {State}(fields:Key->option(Slot State))m kind required R:
 SlotEndpoints fields m kind ->SlotPayloads fields m R ->forall fuel i want seen o values(state:State),
 R o state ->recordSourceFuel fuel m kind required i want seen o=Some values ->
 PayloadResult R values(successOnly(scanLoop fields required(frontInput m)i want seen state)).
Proof.
 intros Slots Payloads;induction fuel as[|fuel IH];intros i want seen o values state Related Run;[discriminate|].
 rewrite object_member;cbn[recordSourceFuel]in Run;unfold recordStep,recordFieldStep in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - cbn[finishComplete PayloadResult];injection Run as Values;auto.
 - cbn[finishComplete];destruct(trailing&&negb(seen=?0)),(negb(Nat.land seen required=?required));
   injection Run as Values;subst;cbn[PayloadResult];eauto.
 - cbn[finishComplete];specialize(Slots key);destruct(fields key)as[slot|]eqn:Field.
   + destruct Slots as[Mask[Nonzero Reader]];rewrite Mask in Run.
     assert(Bit:(mask slot=?0)=false)by(apply Nat.eqb_neq;exact Nonzero).
     rewrite Bit in Run;destruct(negb(Nat.land seen(mask slot)=?0));
      [injection Run as Values;subst;reflexivity|].
     destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Value Bound]].
     rewrite(Reader position value state ltac:(lia))in Run.
     destruct(read slot(frontInput m)value state)as[next endpoint|tag errorPosition]eqn:Read.
     * cbn[readerEnd]in Run;destruct(position<?endpoint)eqn:Progress.
       -- eapply IH;[|exact Run].
          eapply Payloads;[exact Field|exact Value|exact Related|exact Read|apply Nat.ltb_lt;exact Progress].
       -- injection Run as Values;subst;reflexivity.
     * cbn[readerEnd Nat.ltb]in Run;injection Run as Values;subst;reflexivity.
   + rewrite Slots in Run;cbn[Nat.eqb]in Run;injection Run as Values;subst;reflexivity.
Qed.
Theorem source_record_payload {State}(fields:Key->option(Slot State))m kind required R i want seen o(state:State):
 SlotEndpoints fields m kind ->SlotPayloads fields m R ->R o state ->seen<32 ->
 PayloadResult R(recordSourceLoop m kind required i want seen o)
  (successOnly(scanLoop fields required(frontInput m)i want seen state)).
Proof.
 intros Slots Payloads Related Seen;eapply source_record_fuel_payload;try eassumption.
 apply(source_record_model(Datatypes.S(List.length(frontInput m))));lia.
Qed.
End AguaLFrontSourceRecordPayloadRelation.
Print Assumptions AguaLFrontSourceRecordPayloadRelation.source_record_payload.
