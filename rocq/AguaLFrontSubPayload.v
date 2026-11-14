(** The four-slot source subPut operation from ConAgua/Front/LineRec.lean,
    and its exact relation to the actual sub_rec local-state writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Import ListNotations X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubPayload.
Record Payload:=payload{payload0:word;payload1:word;payload2:word;payload3:word}.
Definition emptyPayload:=payload(W 0)(W 0)(W 0)(W 0).
Definition statePayload s:=payload(locals s 6%nat)(locals s 7%nat)(locals s 8%nat)(locals s 9%nat).
Definition payloadWords ending o:=[ending;payload0 o;payload1 o;payload2 o;payload3 o].
Definition subPut m key value ending o:=
 if subKey0 key then payload(readNatValue m value ending)(payload1 o)(payload2 o)(payload3 o)else
 if subKey1 key then payload(payload0 o)(readNatValue m value ending)(payload2 o)(payload3 o)else
 if eqb key(W 64)then payload(payload0 o)value(payload2 o)(payload3 o)else
 if subKey2 key then payload(payload0 o)(payload1 o)(readNatValue m value ending)(payload3 o)else
 if eqb key(W 34)then payload(payload0 o)(payload1 o)(payload2 o)(readNatValue m value ending)else
 if eqb key(W 56)then payload(payload0 o)(add value(W 1))(sub ending(W 1))(payload3 o)else o.
Local Opaque word byte U W eqb readNatValue.
Lemma sub_read_model_state fuel s slot t:subReadModel fuel s slot=Some t ->
 t=setLoc s slot(readNatValue(heap s)(locals s 13%nat)(locals s 14%nat)).
Proof.
 unfold subReadModel;destruct(readNatModel fuel(heap s)(locals s 13%nat)(locals s 14%nat))as[value|]eqn:Read;
 cbn[option_map];intro Run;[|discriminate].
 pose proof(read_nat_model_value _ _ _ _ _ Read);congruence.
Qed.
Theorem sub_slots_payload fuel s t:subSlotsModel fuel s=Some t ->
 statePayload t=subPut(heap s)(locals s 12%nat)(locals s 13%nat)(locals s 14%nat)(statePayload s).
Proof.
 unfold subSlotsModel,subPut.
 destruct(subKey0(locals s 12%nat));[intro Run;rewrite(sub_read_model_state _ _ _ _ Run);reflexivity|].
 destruct(subKey1(locals s 12%nat));[intro Run;rewrite(sub_read_model_state _ _ _ _ Run);reflexivity|].
 destruct(eqb(locals s 12%nat)(W 64));[intro Run;injection Run as State;subst;reflexivity|].
 destruct(subKey2(locals s 12%nat));[intro Run;rewrite(sub_read_model_state _ _ _ _ Run);reflexivity|].
 destruct(eqb(locals s 12%nat)(W 34));[intro Run;rewrite(sub_read_model_state _ _ _ _ Run);reflexivity|].
 destruct(eqb(locals s 12%nat)(W 56));intro Run;injection Run as State;subst;reflexivity.
Qed.
Lemma sub_save_state_payload s:statePayload(subSaveState s)=statePayload s.
Proof. reflexivity. Qed.
Theorem sub_save_payload fuel s t:subSaveModel fuel s=Some t ->
 statePayload t=subPut(heap s)(locals s 12%nat)(locals s 13%nat)(locals s 14%nat)(statePayload s).
Proof.
 unfold subSaveModel;destruct(subSlotsModel fuel s)as[slots|]eqn:Slots;cbn[option_map];intro Run;[|discriminate].
 injection Run as State;subst;rewrite sub_save_state_payload;apply(sub_slots_payload _ _ _ Slots).
Qed.
End AguaLFrontSubPayload.
Print Assumptions AguaLFrontSubPayload.sub_slots_payload.
Print Assumptions AguaLFrontSubPayload.sub_save_payload.
