(** Payload provenance tied to the real seen-field mask. Closing a successful
    record discharges required-field provenance rather than assuming pointers
    were initialized by the caller. *)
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
Module AguaLFrontSourceRecordSeenPayload.
Definition SeenSlotPayloads {State}(fields:Key->option(Slot State))m(R:nat->Payload->State->Prop):Prop:=
 forall key slot,fields key=Some slot ->forall seen position value state o endpoint next,
 position<value ->R seen o state ->read slot(frontInput m)value state=Success next endpoint ->position<endpoint ->
 R(Nat.lor seen(mask slot))(subPut m(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))(W(Z.of_nat endpoint))o)next.
Definition SeenPayloadResult {State}(R:nat->Payload->State->Prop)required values(r:option(State*nat)):Prop:=match r with
 |None=>values=subRecordError
 |Some(state,endpoint)=>exists seen o,Nat.land seen required=required /\
   values=payloadWords(W(Z.of_nat endpoint))o /\ R seen o state end.
Theorem source_record_fuel_seen_payload {State}(fields:Key->option(Slot State))m kind required R:
 SlotEndpoints fields m kind ->SeenSlotPayloads fields m R ->forall fuel i want seen o values(state:State),
 R seen o state ->recordSourceFuel fuel m kind required i want seen o=Some values ->
 SeenPayloadResult R required values(successOnly(scanLoop fields required(frontInput m)i want seen state)).
Proof.
 intros Slots Payloads;induction fuel as[|fuel IH];intros i want seen o values state Related Run;[discriminate|].
 rewrite object_member;cbn[recordSourceFuel]in Run;unfold recordStep,recordFieldStep in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - cbn[finishComplete SeenPayloadResult];injection Run as Values;auto.
 - cbn[finishComplete];destruct(trailing&&negb(seen=?0));[injection Run as Values;subst;reflexivity|].
   destruct(negb(Nat.land seen required=?required))eqn:Required;[injection Run as Values;subst;reflexivity|].
   injection Run as Values;subst;apply negb_false_iff,Nat.eqb_eq in Required.
   cbn[SeenPayloadResult];exists seen,o;repeat split;assumption||reflexivity.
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
Theorem source_record_seen_payload {State}(fields:Key->option(Slot State))m kind required R i want seen o(state:State):
 SlotEndpoints fields m kind ->SeenSlotPayloads fields m R ->R seen o state ->seen<32 ->
 SeenPayloadResult R required(recordSourceLoop m kind required i want seen o)
  (successOnly(scanLoop fields required(frontInput m)i want seen state)).
Proof.
 intros Slots Payloads Related Seen;eapply source_record_fuel_seen_payload;try eassumption.
 apply(source_record_model(Datatypes.S(List.length(frontInput m))));lia.
Qed.
End AguaLFrontSourceRecordSeenPayload.
Print Assumptions AguaLFrontSourceRecordSeenPayload.source_record_seen_payload.
