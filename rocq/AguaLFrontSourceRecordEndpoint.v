(** Erasing the four stored payload words gives the real source object's
    endpoint. The slot interface is local: concrete schema readers discharge
    it independently of the recursive record simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordMasks AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordLoop AguaLFrontSourceSubEnd AguaLFrontSourceMemberView
 AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix
 AguaLFrontSourceObjectMember ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordMasks AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordLoop AguaLFrontSourceSubEnd AguaLFrontSourceMemberView
 AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix
 AguaLFrontSourceObjectMember ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEndpoint.
Definition SlotEndpoints {State}(fields:Key->option(Slot State))m kind:=
 forall key,match fields key with
 |None=>recordBit kind key=0
 |Some slot=>recordBit kind key=mask slot /\ mask slot<>0 /\
   forall position value state,position<value ->
    subEnd(frontInput m)position key value=readerEnd(read slot(frontInput m)value state) end.
Definition optionEndpoint {A}(r:option(A*nat)):word:=match r with
 |None=>W 0|Some(_,endpoint)=>W(Z.of_nat endpoint)end.
Lemma result_endpoint {A}(r:Result A):optionEndpoint(successOnly r)=W(Z.of_nat(readerEnd r)).
Proof. destruct r;reflexivity. Qed.
Theorem source_record_fuel_endpoint {State}(fields:Key->option(Slot State))m kind required:
 SlotEndpoints fields m kind ->forall fuel i want seen o values(state:State),
 recordSourceFuel fuel m kind required i want seen o=Some values ->
 hd(W 0)values=optionEndpoint(successOnly(scanLoop fields required(frontInput m)i want seen state)).
Proof.
 intro Slots;induction fuel as[|fuel IH];intros i want seen o values state Run;[discriminate|].
 rewrite object_member;cbn[recordSourceFuel]in Run;unfold recordStep,recordFieldStep in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - cbn[finishComplete];injection Run as Values;subst;reflexivity.
 - cbn[finishComplete];destruct(trailing&&negb(seen=?0)),(negb(Nat.land seen required=?required));
   injection Run as Values;subst;reflexivity.
 - cbn[finishComplete];specialize(Slots key);destruct(fields key)as[slot|]eqn:Field.
   + destruct Slots as[Mask[Nonzero Reader]];rewrite Mask in Run.
     assert(Bit:(mask slot=?0)=false)by(apply Nat.eqb_neq;exact Nonzero).
     rewrite Bit in Run;destruct(negb(Nat.land seen(mask slot)=?0));
      [injection Run as Values;subst;reflexivity|].
     destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Value Bound]].
     rewrite(Reader position value state ltac:(lia))in Run.
     destruct(read slot(frontInput m)value state)as[next endpoint|tag errorPosition]eqn:Read.
     * cbn[readerEnd]in Run;destruct(position<?endpoint)eqn:Progress;
       [eapply IH;exact Run|injection Run as Values;subst;reflexivity].
     * cbn[readerEnd Nat.ltb]in Run;injection Run as Values;subst;reflexivity.
   + rewrite Slots in Run;cbn[Nat.eqb]in Run;injection Run as Values;subst;reflexivity.
Qed.
Theorem source_record_endpoint {State}(fields:Key->option(Slot State))m kind required i want seen o(state:State):
 SlotEndpoints fields m kind ->seen<32 ->
 hd(W 0)(recordSourceLoop m kind required i want seen o)=
 W(Z.of_nat(readerEnd(scanLoop fields required(frontInput m)i want seen state))).
Proof.
 intros Slots Seen;rewrite <-result_endpoint.
 eapply source_record_fuel_endpoint;[exact Slots|].
 apply(source_record_model(Datatypes.S(List.length(frontInput m))));lia.
Qed.
End AguaLFrontSourceRecordEndpoint.
Print Assumptions AguaLFrontSourceRecordEndpoint.source_record_endpoint.
